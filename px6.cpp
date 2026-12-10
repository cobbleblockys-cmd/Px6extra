// PX 6. Build:
// emcc px6.cpp -O3 -flto --no-entry -sSTANDALONE_WASM -sINITIAL_MEMORY=33554432 -o px6.wasm
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#ifdef __EMSCRIPTEN__
#include <emscripten.h>
#define API extern "C" EMSCRIPTEN_KEEPALIVE
extern "C" __attribute__((import_module("env"),import_name("px_now"))) double px_now();
#else
#include <chrono>
#define API extern "C"
double px_now(){return std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count();}
#endif
enum{P=1,N,B,R,Q,K,INF=32000,MATE=31000};
struct Pos{uint8_t b[64];int side,castle,ep,half,king[2];uint64_t key;};
struct TT{uint64_t key;int16_t score;uint16_t move;int8_t depth,flag;};
static int io[8192],hist[2][4096],killer[128][2],qmax,style;
static TT tt[1<<20];
static uint64_t Z[16][64],ZS,ZC[16],ZE[65],path[256];
static long nodes; static double stopAt; static bool stopped;
static const int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static const int KD[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}};
static uint64_t seed=88172645463325252ULL;
static uint64_t rnd(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static inline bool on(int f,int r){return !((f|r)&~7);}
static bool attacked(const Pos&p,int s,int by){
  int f=s&7,r=s>>3,c=by<<3,pr=r+(by?-1:1);
  for(int d=-1;d<2;d+=2) if(on(f+d,pr)&&p.b[pr*8+f+d]==(P|c)) return true;
  for(int i=0;i<8;i++){
    int x=f+KN[i][0],y=r+KN[i][1];
    if(on(x,y)&&p.b[y*8+x]==(N|c)) return true;
    x=f+KD[i][0];y=r+KD[i][1];
    for(int n=1;on(x,y);n++,x+=KD[i][0],y+=KD[i][1]){
      int q=p.b[y*8+x]; if(!q) continue;
      if((q&8)==c){int t=q&7; if(t==Q||t==(i<4?R:B)||(t==K&&n==1)) return true;}
      break;
    }
  }
  return false;
}
static int gen(const Pos&p,int*m,bool caps){
  int n=0,us=p.side;
  for(int s=0;s<64;s++){
    int q=p.b[s]; if(!q||(q>>3)!=us) continue;
    int t=q&7,f=s&7,r=s>>3;
    auto add=[&](int to){m[n++]=s|to<<6;};
    if(t==P){
      int d=us?1:-1,y=r+d; bool last=y==0||y==7;
      auto pawn=[&](int to){ if(last) for(int pr=Q;pr>=N;pr--) m[n++]=s|to<<6|pr<<12; else add(to);};
      for(int x=f-1;x<=f+1;x+=2) if(on(x,y)){int to=y*8+x; if((p.b[to]&&(p.b[to]>>3)!=us)||to==p.ep) pawn(to);}
      if(!p.b[y*8+f]&&(!caps||last)){ pawn(y*8+f); if(r==(us?1:6)&&!p.b[s+16*d]) add(s+16*d);}
      continue;
    }
    bool slide=t>=B&&t<=Q;
    for(int i=(t==B?4:0);i<(t==R?4:8);i++){
      const int*v=t==N?KN[i]:KD[i];
      for(int x=f+v[0],y=r+v[1];on(x,y);x+=v[0],y+=v[1]){
        int to=y*8+x,c=p.b[to];
        if(c){ if((c>>3)!=us) add(to); break;}
        if(!caps) add(to);
        if(!slide) break;
      }
    }
    if(t==K&&!caps&&s==(us?4:60)&&!attacked(p,s,!us)){
      int cr=p.castle>>(us*2);
      if((cr&1)&&!p.b[s+1]&&!p.b[s+2]&&p.b[s+3]==(R|us<<3)&&!attacked(p,s+1,!us)) add(s+2);
      if((cr&2)&&!p.b[s-1]&&!p.b[s-2]&&!p.b[s-3]&&p.b[s-4]==(R|us<<3)&&!attacked(p,s-1,!us)) add(s-2);
    }
  }
  return n;
}
static inline void put(Pos&p,int s,int q){p.key^=Z[p.b[s]][s]^Z[q][s];p.b[s]=q;}
static int keep(int s){return s==60?12:s==63?14:s==56?13:s==4?3:s==7?11:s==0?7:15;}
static bool make(Pos&p,int m){
  int a=m&63,b=m>>6&63,pr=m>>12,q=p.b[a],us=p.side,t=q&7;
  p.half=(t==P||p.b[b])?0:p.half+1;
  if(t==P&&b==p.ep) put(p,b+(us?-8:8),0);
  put(p,b,pr?(pr|us<<3):q); put(p,a,0);
  if(t==K){p.king[us]=b; if(b-a==2){put(p,a+1,p.b[a+3]);put(p,a+3,0);} if(a-b==2){put(p,a-1,p.b[a-4]);put(p,a-4,0);}}
  p.key^=ZE[p.ep+1]^ZC[p.castle];
  p.ep=(t==P&&abs(a-b)==16)?(a+b)/2:-1;
  p.castle&=keep(a)&keep(b);
  p.key^=ZE[p.ep+1]^ZC[p.castle]^ZS;
  p.side=!us;
  return !attacked(p,p.king[us],!us);
}
static int eval(const Pos&p){
  static const int MG[7]={0,82,337,365,477,1025,0},EG[7]={0,100,290,310,530,960,0},PH[7]={0,0,1,1,2,4,0};
  int mg=0,eg=0,ph=0,bish[2]={0,0},pawns[2][10]={};
  for(int s=0;s<64;s++) if((p.b[s]&7)==P) pawns[p.b[s]>>3][(s&7)+1]++;
  for(int s=0;s<64;s++){
    int q=p.b[s]; if(!q) continue;
    int t=q&7,c=q>>3,f=s&7,r=s>>3,rel=c?r:7-r,a=MG[t],e=EG[t];
    int cen=6-(abs(2*f-7)+abs(2*r-7))/2;
    ph+=PH[t];
    if(t==P){
      a+=rel*rel*2+(f>1&&f<6?rel*4:0); e+=rel*rel*3;
      if(pawns[c][f+1]>1){a-=10;e-=18;}
      if(!pawns[c][f]&&!pawns[c][f+2]){a-=14;e-=12;}
      bool passed=true;
      for(int y=r+(c?1:-1);y>0&&y<7&&passed;y+=c?1:-1)
        for(int x=f-1;x<=f+1;x++) if(on(x,y)&&p.b[y*8+x]==(P|(!c)<<3)) passed=false;
      if(passed){a+=rel*rel*2;e+=rel*rel*5;}
    } else if(t==K){
      a=(rel==0?20:-18*rel)+(f<3||f>5?25:-15); e=cen*10;
      int y=r+(c?1:-1);
      for(int x=f-1;x<=f+1;x++) if(on(x,y)&&p.b[y*8+x]==(P|c<<3)) a+=14;
    } else {
      int mob=0;
      for(int i=(t==B?4:0);i<(t==R?4:8);i++){
        const int*v=t==N?KN[i]:KD[i];
        for(int x=f+v[0],y=r+v[1];on(x,y);x+=v[0],y+=v[1]){
          int o=p.b[y*8+x];
          if(!o||(o>>3)!=c) mob++;
          if(o||t==N) break;
        }
      }
      int w=t==Q?1:t==R?3:4; a+=mob*w; e+=mob*w;
      if(t==N){a+=cen*7-20;e+=cen*5-15;}
      if(t==B){a+=cen*4;bish[c]++;}
      if(t==R){ if(!pawns[c][f+1]) a+=pawns[!c][f+1]?12:28; if(rel==6){a+=15;e+=25;}}
    }
    mg+=c?-a:a; eg+=c?-e:e;
  }
  for(int c=0;c<2;c++) if(bish[c]>1){mg+=c?-28:28;eg+=c?-48:48;}
  if(ph>24) ph=24;
  int v=(mg*ph+eg*(24-ph))/24;
  return (p.side?-v:v)+12;
}
static int search(const Pos&p,int alpha,int beta,int depth,int ply,bool nul){
  if((++nodes&1023)==0&&px_now()>stopAt) stopped=true;
  if(stopped) return 0;
  path[ply]=p.key;
  if(ply){
    if(p.half>=100) return 0;
    for(int i=ply-4;i>=0&&i>=ply-p.half;i-=2) if(path[i]==p.key) return 0;
    for(int i=0;i<io[78]&&i<100;i++){ extern uint64_t repKey[]; if(repKey[i]==p.key) return 0;}
  }
  bool chk=attacked(p,p.king[p.side],!p.side),pv=beta-alpha>1;
  if(chk&&ply<60) depth++;
  bool qs=depth<=0;
  if(ply>=100) return eval(p);
  TT&e=tt[p.key&((1<<20)-1)];
  int hm=0;
  if(e.key==p.key){
    hm=e.move; int s=e.score; if(s>MATE-200) s-=ply; if(s<-MATE+200) s+=ply;
    if(!pv&&e.depth>=(qs?0:depth)&&(e.flag==0||(e.flag==1&&s>=beta)||(e.flag==2&&s<=alpha))) return s;
  }
  int best=-INF,stand=chk?-INF:eval(p),old=alpha;
  if(qs){
    if(!chk){ best=stand; if(stand>=beta||depth<-qmax) return stand; if(stand>alpha) alpha=stand;}
  } else if(!pv&&!chk){
    if(depth<=6&&stand-85*depth>=beta&&abs(beta)<MATE-200) return stand;
    bool big=false; for(int s=0;s<64;s++) if(p.b[s]&&(p.b[s]>>3)==p.side&&(p.b[s]&7)>P&&(p.b[s]&7)<K) big=true;
    if(nul&&big&&depth>=3&&stand>=beta){
      Pos c=p; c.key^=ZS^ZE[c.ep+1]^ZE[0]; c.ep=-1; c.side^=1; c.half=0;
      int s=-search(c,-beta,-beta+1,depth-3-depth/4,ply+1,false);
      if(s>=beta&&!stopped) return beta;
    }
  }
  int m[256],sc[256],n=gen(p,m,qs&&!chk),legal=0,bm=0;
  for(int i=0;i<n;i++){
    int a=m[i]&63,b=m[i]>>6&63,v=p.b[b]&7,pr=m[i]>>12;
    sc[i]=m[i]==hm?1<<30: (v||pr)?(1<<26)+(v+pr)*100-(p.b[a]&7): m[i]==killer[ply][0]?1<<25: m[i]==killer[ply][1]?1<<24: hist[p.side][m[i]&4095];
  }
  for(int i=0;i<n;i++){
    int j=i; for(int k=i+1;k<n;k++) if(sc[k]>sc[j]) j=k;
    int mv=m[j]; m[j]=m[i]; sc[j]=sc[i];
    bool quiet=!p.b[mv>>6&63]&&!(mv>>12);
    Pos c=p; if(!make(c,mv)) continue;
    legal++;
    if(!pv&&!chk&&quiet&&!qs&&depth<=4&&legal>4+depth*depth&&best>-MATE+200) continue;
    int s;
    if(legal==1||qs) s=-search(c,-beta,-alpha,depth-1,ply+1,true);
    else{
      int red=(depth>=3&&quiet&&!chk&&legal>3)?1+(legal>8)+(depth>7&&legal>16)-pv:0;
      s=-search(c,-alpha-1,-alpha,depth-1-red,ply+1,true);
      if(s>alpha&&red) s=-search(c,-alpha-1,-alpha,depth-1,ply+1,true);
      if(s>alpha&&s<beta) s=-search(c,-beta,-alpha,depth-1,ply+1,true);
    }
    if(stopped) return 0;
    if(s>best){best=s;bm=mv;}
    if(s>alpha) alpha=s;
    if(alpha>=beta){
      if(quiet&&!qs){ if(killer[ply][0]!=mv){killer[ply][1]=killer[ply][0];killer[ply][0]=mv;} int&h=hist[p.side][mv&4095]; h+=depth*depth; if(h>1<<22) for(int*x=&hist[0][0],k=0;k<8192;k++) x[k]/=2;}
      break;
    }
  }
  if(!legal&&(!qs||chk)) return chk?-MATE+ply:0;
  int s=best; if(s>MATE-200) s+=ply; if(s<-MATE+200) s-=ply;
  e={p.key,(int16_t)s,(uint16_t)bm,(int8_t)(depth<0?0:depth),(int8_t)(best>=beta?1:best>old?0:2)};
  return best;
}
uint64_t repKey[100];
static Pos load(const int*a){
  Pos p; memset(&p,0,sizeof p);
  p.side=a[64];p.castle=a[65]&15;p.ep=a[66];
  for(int s=0;s<64;s++){put(p,s,a[s]); if((a[s]&7)==K) p.king[a[s]>>3]=s;}
  p.key^=ZC[p.castle]^ZE[p.ep+1]^(p.side?ZS:0);
  return p;
}
API void px_init(){
  for(int i=1;i<16;i++) for(int s=0;s<64;s++) Z[i][s]=rnd();
  for(int i=0;i<16;i++) ZC[i]=rnd();
  for(int i=0;i<65;i++) ZE[i]=rnd();
  ZS=rnd();
}
API int* px_io(){return io;}
static long perft(const Pos&p,int d){
  int m[256],n=gen(p,m,false); long t=0;
  for(int i=0;i<n;i++){Pos c=p; if(make(c,m[i])) t+=d>1?perft(c,d-1):1;}
  return t;
}
API int px_perft(int d){Pos p=load(io);return (int)perft(p,d);}
API void px_search(){
  Pos p=load(io); p.half=io[67];
  int mode=io[69],ms=io[70],maxd=io[71]>0?io[71]:1,noise=io[73]/1000;
  qmax=mode==2?32:io[72]; style=io[76]; seed^=(uint64_t)io[77]*2654435761u+1;
  for(int i=0;i<io[78]&&i<100;i++) repKey[i]=load(io+100+i*67).key;
  memset(killer,0,sizeof killer); memset(hist,0,sizeof hist);
  int m[256],n=gen(p,m,false),root[256],r=0;
  for(int i=0;i<n;i++){Pos c=p; if(make(c,m[i])) root[r++]=m[i];}
  if(!r){io[6]=0;return;}
  nodes=0;stopped=false;
  double t0=px_now(); stopAt=t0+(ms>0?ms:50);
  int best=root[mode==0?rnd()%r:0],score=0,done=0;
  for(int d=1;mode&&d<=maxd&&d<64;d++){
    int alpha=-INF,bi=0,bs=-INF;
    path[0]=p.key;
    for(int i=0;i<r;i++){
      Pos c=p; make(c,root[i]);
      int jit=noise?(int)(rnd()%(2*noise+1))-noise:0,s;
      if(i==0||noise) s=-search(c,-INF,noise?INF:-alpha,d-1,1,true);
      else{ s=-search(c,-alpha-1,-alpha,d-1,1,true); if(s>alpha) s=-search(c,-INF,-alpha,d-1,1,true);}
      if(stopped) break;
      s+=jit;
      if(s>bs){bs=s;bi=i;} if(s>alpha) alpha=s;
    }
    if(bs>-INF){ best=root[bi];score=bs; for(int i=bi;i>0;i--) root[i]=root[i-1]; root[0]=best;}
    if(stopped) break;
    done=d;
    if(abs(score)>MATE-200||(mode==2&&px_now()-t0>ms*0.6)) break;
  }
  io[0]=best&63;io[1]=best>>6&63;io[2]=best>>12;io[3]=score;io[4]=done;io[5]=(int)nodes;io[6]=1;
}
#ifdef TEST
#include <stdio.h>
int main(){
  px_init(); int back[8]={4,2,3,5,6,3,2,4};
  for(int i=0;i<8;i++){io[i]=8+back[i];io[8+i]=9;io[48+i]=1;io[56+i]=back[i];}
  io[65]=15;io[66]=-1;io[69]=2;io[70]=2000;io[71]=64;
  printf("perft4=%d\n",px_perft(4));
  px_search(); printf("move %d-%d depth %d nodes %d score %d\n",io[0],io[1],io[4],io[5],io[3]);
}
#endif
