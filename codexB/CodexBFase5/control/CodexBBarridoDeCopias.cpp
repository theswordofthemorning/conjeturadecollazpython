#include "CodexBVueltaDeCopias.hpp"

int main(int n,char** argv) {
    assert(n==4);
    int q=atoi(argv[1]),r=atoi(argv[2]);
    assert(q>=13 && q<=18 && (r==3||r==4));
    Barrido a(q,r,atoll(argv[3]));a.barre();
}
