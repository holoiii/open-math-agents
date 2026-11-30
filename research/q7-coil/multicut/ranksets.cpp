#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using U=uint64_t;
struct Classifier {
  int d,k,N;
  U all,at[64]{}, selected;
  std::vector<std::array<int,64>> actions;
  std::vector<U> seen;
  unsigned ranks[8][8][256]{};
  unsigned seenN=0;
  unsigned rank(U D) {
    D >>= 1;
    unsigned out=0, count=0;
    for(int block=0; D; D>>=8, ++block) {
      unsigned byte=D&255;
      out+=ranks[block][count][byte];
      count+=std::popcount(byte);
    }
    return out;
  }
  bool put(U D) {
    auto key=rank(D); U b=U(1)<<(key%64);
    if(seen[key/64]&b)return false;
    seen[key/64]|=b; ++seenN;return true;
  }

  long long inputs=0,active=0,classes=0;
  int upper[100]{},spread[65]{};
  Classifier(int d_,int k_):d(d_),k(k_),N(1<<d),all(N==64?~0ULL:(U(1)<<N)-1) {
    unsigned long long ch[65][9]{};
    for(int row=0;row<65;row++){
      ch[row][0]=1;
      for(int col=1;col<=row && col<9;col++)ch[row][col]=ch[row-1][col-1]+ch[row-1][col];
    }
    seen.resize((ch[N-1][k-1]+63)/64);
    for(int block=0;block<8;block++)for(int count=0;count<8;count++)for(int bits=0;bits<256;bits++){
      int j=count;
      for(unsigned bs=bits;bs;bs&=bs-1){int ell=block*8+std::countr_zero(bs);if(++j<=k-1)ranks[block][count][bits]+=ch[ell][j];}
    }
    for(int v=0;v<N;v++)for(int j=0;j<d;j++)at[v]|=U(1)<<(v^(1<<j));
    std::array<int,6> p{0,1,2,3,4,5};
    do {
      std::array<int,64> t{};
      for(int v=1;v<N;v++) t[v]=t[v&(v-1)]|(1<<p[std::countr_zero(unsigned(v))]);
      actions.push_back(t);
    }while(std::next_permutation(p.begin(),p.begin()+d));
  }
  void handle(U D){
    ++inputs;if(!put(D))return;++classes;
    int a[10],n=0;U h=0;for(U w=D;w;w&=w-1){int x=std::countr_zero(w);a[n++]=x;h|=at[x];}
    int lim=N+3*k-std::popcount(h);
    ++upper[lim];++spread[std::popcount(h)];
    printf("%016llx %d %d\n",(unsigned long long)D,lim,std::popcount(h));
    for(const auto&t:actions)for(int i=0;i<k;i++){U B=0;for(int j=0;j<k;j++)B|=U(1)<<t[a[j]^a[i]];put(B);}
  }
  void each(int left,U D,U options){
    if(left==0){handle(D);return;}
    while(std::popcount(options)>=left){
      int v=std::countr_zero(options);options&=options-1;
      each(left-1,D|(U(1)<<v),options&~at[v]);
    }
  }
  void run(){each(k-1,1,all&~(1|at[0]));fprintf(stderr,"Q%d k=%d anchored %lld visited %lu allsets %lld classes %lld\n",d,k,inputs,((size_t)seenN),inputs*N/k,classes);for(int i=0;i<100;i++)if(upper[i])fprintf(stderr,"%d:%d ",i,upper[i]);fputc('\n',stderr);if(inputs!=(long long)((size_t)seenN))abort();}
};
int main(int argc,char**argv){if(argc!=3)return 2;int d=atoi(argv[1]),k=atoi(argv[2]);if(d<3||d>6||k<2||k>8)return 2;Classifier(d,k).run();}
