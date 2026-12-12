#include <stdio.h>
#include <stdlib.h>
#define MAXV 40
typedef unsigned long long u64;
int MODE; long long nodes=0, leaves=0; int maxE=0; long long found=0;
int nv; u64 nb[MAXV]; int deg[MAXV]; int ne; int proc;
int eu[80], ev[80];
static inline int P(int a){return a<proc;}
static inline int farc(int a,int c){
  if(!P(a)) return 0; if(a==c) return 0; if(nb[a]>>c&1) return 0;
  u64 m=nb[a]; while(m){int b=__builtin_ctzll(m); m&=m-1; if(!(P(b)||P(c))) return 0; if(nb[b]>>c&1) return 0;}
  return 1;}
static inline int fc(int a,int c){return farc(a,c)||farc(c,a);}
static int doomed(int i,int j){int a=eu[i],b=ev[i],c=eu[j],d=ev[j]; return fc(a,c)&&fc(a,d)&&fc(b,c)&&fc(b,d);}
// short cycle through x of length <= g
static int cyc3(int x){ u64 m=nb[x]; while(m){int y=__builtin_ctzll(m); m&=m-1; if(nb[x]&nb[y]) return 1;} return 0;}
static int cyc4(int x){ u64 m=nb[x]; while(m){int y=__builtin_ctzll(m); m&=m-1; u64 m2=nb[x]&~((2ull<<y)-1); while(m2){int z=__builtin_ctzll(m2); m2&=m2-1; if(nb[y]&nb[z]&~(1ull<<x)) return 1;}} return 0;}
static int cyc5(int x){ u64 m=nb[x]; while(m){int y=__builtin_ctzll(m); m&=m-1; u64 m2=nb[x]&~(1ull<<y); while(m2){int z=__builtin_ctzll(m2); m2&=m2-1;
   u64 p=nb[y]&~(1ull<<x); while(p){int a=__builtin_ctzll(p); p&=p-1; if(a==z) continue; if(nb[a]&nb[z]&~(1ull<<x)&~(1ull<<y)) return 1;}}} return 0;}
int girthmin(){ return MODE==3?4: MODE==4?5: MODE==5?6: 0; }
int rootcheck(){ // returns 1 if root condition violated (decided)
  u64 R=nb[0]|nb[1]; if(!(proc>=2 && (R>>proc)==0)) return 0; // all nbrs of 0,1 processed
  u64 A=nb[0]&~2ull, B=nb[1]&~1ull;
  if(MODE==2){ return (A&B)==0; }
  if(MODE==3){ u64 m=A; while(m){int a=__builtin_ctzll(m); m&=m-1; if(nb[a]&B) return 0;} return 1; }
  if(MODE==4){ u64 m=A; while(m){int a=__builtin_ctzll(m); m&=m-1; u64 mb=B; while(mb){int b=__builtin_ctzll(mb); mb&=mb-1; if(nb[a]&nb[b]) return 0;}} return 1;}
  return 0;}
void search(){
  nodes++;
  if(proc==nv){ for(int i=0;i<ne;i++)for(int j=i+1;j<ne;j++) if(doomed(i,j)) return; }
  else if(proc>0){ int x=proc-1; for(int i=0;i<ne;i++) if(eu[i]==x||ev[i]==x) for(int j=0;j<ne;j++) if(j!=i&&doomed(i,j)) return; }
  if(rootcheck()) return;
  if(proc==nv){ leaves++; if(ne>maxE)maxE=ne; if(ne>=23) found++; return; }
  int x=proc; int fr=3-deg[x];
  int cand[MAXV],nc=0;
  for(int y=x+1;y<nv;y++) if(deg[y]<3 && !(nb[x]>>y&1)) cand[nc++]=y;
  int REG = MODE>=2;
  for(u64 S=0;S<(1ull<<nc);S++){
    int k=__builtin_popcountll(S); if(k>fr) continue;
    int lo = REG? fr-k : 0;
    for(int nw=lo;nw<=fr-k;nw++){
      if(MODE==1 && x==0 && deg[0]+k+nw>2) continue;
      int sne=ne,snv=nv;
      for(int i=0;i<nc;i++) if(S>>i&1){int y=cand[i]; nb[x]|=1ull<<y; nb[y]|=1ull<<x; deg[x]++;deg[y]++; eu[ne]=x;ev[ne]=y;ne++;}
      for(int i=0;i<nw;i++){int y=nv++; nb[y]=1ull<<x; deg[y]=1; nb[x]|=1ull<<y; deg[x]++; eu[ne]=x;ev[ne]=y;ne++;}
      int g=girthmin(); int bad=0;
      if(g>=4 && cyc3(x)) bad=1; if(!bad&&g>=5&&cyc4(x)) bad=1; if(!bad&&g>=6&&cyc5(x)) bad=1;
      proc++;
      if(!bad) search();
      proc--;
      for(int i=ne-1;i>=sne;i--){int a=eu[i],b=ev[i]; nb[a]&=~(1ull<<b); nb[b]&=~(1ull<<a); deg[a]--;deg[b]--;}
      ne=sne;nv=snv;
    }
  }
}
int main(int c,char**v){MODE=atoi(v[1]); nv=2;nb[0]=2;nb[1]=1;deg[0]=deg[1]=1;ne=1;eu[0]=0;ev[0]=1;proc=0;
 search(); printf("MODE=%d nodes %lld leaves %lld maxE %d found>=23: %lld\n",MODE,nodes,leaves,maxE,found);}
