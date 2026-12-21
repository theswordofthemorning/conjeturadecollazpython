# Cuánto puede aportar el sumando impar

F4-94 a F4-97. Prueba escrita con aritmética racional y dos cálculos
locales. Usamos \(T(x)=x/2\) si \(x\) es par y \(T(x)=(3x+1)/2\)
si es impar, en los enteros positivos. Para \(x_i=T^i(x)\),
\(0\le i\le d\), las **entradas** son \(x_i\) con \(i<d\).
Se exige que sean distintas entre sí. Se admite volver a una entrada
en el último destino. Parar en 1 cuando se calcula una demora.

Si \(W\) es el número de entradas impares, escribimos
\[
 P=\frac{2^d x_d}{3^W x}
    =\prod_{i<d,\ x_i\ {\rm impar}}\left(1+\frac1{3x_i}\right).
\]
El producto vacío vale 1. Se obtienen las siguientes cotas estrictas.

| Hipótesis sobre cada entrada | Cota superior de \(P\) | Datos necesarios |
|---|---:|---|
| \(x_i\ge2^{71}\) | 1,02408 | Sólo la cota alta de F4-95 |
| \(x_i>1\) | 1,391645 | F4-94, F4-95 y F4-96 |
| \(x_i>1\) con récord externo | 1,295472 | F4-95 y demora clásica \(\le2455\) bajo \(2^{64}\) |

En [Bandas](BANDAS.md) se emplea **sólo la primera** con redondeo
a 1,0241. No hace falta conocer el destino de los caminos altos.
La tercera cifra es condicional. Si se sale de 1, el paso \(1\to2\)
ya aporta \(4/3\). La distinción entre entradas y último destino importa.

El método de mínimos deslizantes con un desplazamiento está en
[lyapunov_weaver, sección sobre tramos altos](https://rstation.ai/problems/collatz/papers/196).
[Nikzad, Frinkle y Bagherzadeh, teorema 2.22](https://hexagonmath.org/pdf/2611.00033v1#page=1)
tratan la cota \(4/3\). Aquí se detallan los cortes elegidos, la suma
por los bits de la longitud, el redondeo del cálculo y la vía con
censo local. No se reclama prioridad sobre el método.

La [nota de ciclos de Rahil Banthia](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/README.md)
también parte de esta identidad y compara rutas que se reúnen.
[Del periodo a los encuentros](CICLOS_Y_ENCUENTROS.md) aplica sus
controles a caminos abiertos de una clase con mínimo mayor que 1,
incluso si hay entradas repetidas.

## Parte alta de F4-95

Fijar \(X\ge7\) y suponer \(x_i\ge X\) para \(i<d\).
Entonces \(x_d\ge X/2\). En cualquier posición, fijar sus paridades
futuras y aplicar las ramas afines a una variable real, tal como en
[Afín](AFIN.md). Para los \(j\) primeros pasos de esa palabra,
\[
 F_j(u)=G_j u+c_j,\qquad G_j=3^{w_j}/2^j,\qquad
 D_j=3+\frac{c_j-3}{G_j}.
\]
Aquí \(c_j\) es **el sumando ya dividido** por \(2^j\).
Sea \(U_k=\max(0,\min_{1\le j\le k}D_j)\) si \(k>0\),
y \(U_0=4/3\). El primer paso da \(D_1=-3\) en pares y \(4/3\)
en impares. Por tanto \(0\le U_{k+1}\le U_k\le4/3\).

Desde \(i=0\), elegir un bloque con \(j\) que minimice \(D_j\)
entre los \(d-i\) pasos restantes. Avanzar hasta \(i+j\) y repetir.
Para todo bloque elegido,
\[
 \frac{x_{i+j}-3}{G_j(x_i-3)}=1+\frac{D_j}{x_i-3}>0 .
\]
Al multiplicar y tomar logaritmos, el extremo final cuesta a lo sumo
\(3/(x_d-3)\) y el inicial tiene signo favorable. Con
\(\log(1+u)\le u\) y extendiendo los pagos positivos a todas las entradas,
\[
 \log P\le \frac6{X-6}+\sum_{i<d}\frac{U_{d-i}(x_i)}{x_i-3}.       \tag{1}
\]

### Suma por valores

Sea \(\mu_k\) la media de \(U_k\) en las \(2^k\) palabras equiprobables
de paridades. Para entero \(t\ge1\), sumar los numeradores de (1)
que corresponden a entradas en \([X,X+t)\). Llamar \(A(t)\) a la suma.
Con \(b_k(s)\) el bit \(k\) de \(s\), empezando en cero,
\[
 A(t)\le\tfrac43(\lfloor\log_2 t\rfloor+3)
      +\sum_{k\ge0}2^{k+1}\mu_k b_k(\lfloor t/3\rfloor).        \tag{2}
\]
En efecto, apartar las últimas \(\lfloor\log_2 t\rfloor\) posiciones
o todas si hay menos. Entre las demás, sólo puede haber un impar
múltiplo de tres. Tras él se sale de los múltiplos de tres para siempre.
Los pares no aportan. Partir el intervalo en bloques consecutivos de
\(3\cdot2^k\) enteros según los bits de \(\lfloor t/3\rfloor\).
Sobran a lo sumo dos sitios. En un bloque así, fuera de los múltiplos
de tres, cada palabra de \(k\) pasos aparece dos veces. En efecto, al
añadir \(2^k\) se conservan esos pasos, y al levantar una palabra
su valor final cambia en \(3^{w_k}\), que es impar y permite ambas
paridades siguientes. Ahora \(U_{d-i}\le U_k\) en los sitios conservados,
y la distinción de las entradas permite extender a todo el bloque.

Sumar (2) frente a
\(1/(X-4+t)-1/(X-3+t)\). Cada entrada recupera su denominador en (1).
Para \(n=\lceil\log_2 X\rceil\), la primera parte aporta a lo sumo
\[
 \tfrac43\left(\frac{n+3}{X-3}+2^{-n}\right).
\]
Basta expandir el logaritmo entero como suma de indicadores
\(t\ge2^j,\ j\ge1\), y para \(j>n\) pagar \(2^{-j}\).
El bit \(k\) está encendido para
\((2l+1)L\le t<(2l+2)L,\ L=3\cdot2^k,\ l\ge0\). Su suma telescópica
da como cota para el interior
\[
 I(X)=\frac23\sum_{k\ge0}\mu_k\,\psi\!\left(\frac{X-4}{3\cdot2^k}\right),
 \quad
 \psi(z)=\sum_{l\ge0}\left(\frac1{z+2l+1}-\frac1{z+2l+2}\right)
       =\int_0^1\frac{u^z}{1+u}\,du.                            \tag{3}
\]
Todo el intercambio de sumas e integrales usa términos no negativos.

### Evaluación racional y cola infinita

Sobre \(0\le u\le1\), sustituir \(1/(1+u)\) por su mayorante
\[
 \sum_{a=0}^{25}\frac{(1-u)^a}{2^{a+1}}+\frac{(1-u)^{26}}{2^{26}} .
\]
La identidad geométrica deja exactamente el último término dividido
por \(1+u\). Integrar tras multiplicar por \(u^z\) y redondear cada
\(\psi\) por exceso a unidades de \(10^{-18}\).

Para \(k\ge1\), \(U_k\) es la longitud de los \(s\in[5/3,3]\)
para los que \(F_i(s)>3\) en todo \(1\le i\le k\). En efecto,
\(F_i(s)>3\) equivale a \(s>3-D_i\). Evaluar en los extremos derechos
\(s=(5+4l/R)/3,\ 1\le l\le R=256\), por monotonía. Sólo sobrevive el
primer impar. En unidades de \(1/R\) comienza en \(3R+2l\).
Para cada paso siguiente dividir por dos o aplicar la rama impar.
Descartar los valores \(\le3\) y redondear los otros hacia arriba a la
malla \((2R+i)2^a/R,\ 0\le i<2R,\ a\ge0\), con \(i,a\) enteros.
En el paso \(k\), si quedan \(N_k\) casos contando multiplicidades,
\(\mu_k\le4N_k/(3R2^k)\). Para \(k=0\) tomar \(N_0=R\).

En \(J=320\) parar la malla. Desde un estado vivo \(z>3\), seguir
las ramas afines reales sin redondear con ambas opciones de peso \(1/2\)
hasta llegar a \(\le3\). Mientras esté vivo el proceso, el incremento
medio de \(\log z\) es
\(\tfrac12\log((3+1/z)/4)\le-\tfrac12\log(6/5)<-1/16\).
Al detenerse, el valor aún es mayor que 1. Sumando hasta un tope
finito y luego aumentando el tope, la esperanza de la espera es
\(\le16\log z\le16\,\operatorname{bitlength}(\lfloor z\rfloor)\).
Cada estado redondeado domina al real. Usar este entero para pagar todas
sus supervivencias posteriores, con \(\psi\le1\). Esta ley de palabras
sale de los bloques completos de (2). No se atribuyen bits independientes
a una órbita entera dada.

[productoSimple](control/productoSimple.py) propaga las multiplicidades
e integra por recurrencia. [productoAtras](control/productoAtras.py)
recorre la tabla en sentido inverso, busca los estados por bisección
y desarrolla el polinomio antes de integrar. Ambos usan
\(e^a\le1+a+3a^2/(6-2a)\) para \(0\le a<3\) por la serie exponencial.
Los enteros de [95](evidencia/95.csv) tras la columna de piso son
cotas por exceso en unidades de \(10^{-18}\). Sobre \(2^{71}\)
dan \(\log P\le0{,}023785889852669864\) y
\(P\le1{,}024071034940596016\).

## Tramo medio y final

Fijar \(S=2^{20}\), \(X=3\cdot2^{39}\). Usar (1) hasta la primera
entrada menor que \(X\), o hasta el final. Para cada \(S\le x<X\)
existe una palabra de su trayectoria de longitud \(1\le j\le1024\)
que cumple \(F_j(512)\le512\).

* Si el primer \(G_j<1\) ocurre en los primeros 27 pasos,
  \(c_j/G_j=\sum_{a<j,\ x_a\ {\rm impar}}1/(3G_a)\le j/3\).
  Aquí \(G_0=1\). En cada primer cruce de esos 27 pasos se verifica
  \(j\,3^{w_j}\le1536(2^j-3^{w_j})\) en F4-95.
* Los demás pertenecen a 1762293 clases módulo \(2^{27}\).
  Se verificó en cada origen su llegada a 1. En esa fecha
  \(F_j(512)\le F_j(x)=1\). Las dos implementaciones dieron
  los recuentos y máximos siguientes.

| Tramo semiabierto | Orígenes seguidos | Máximo en \(T\) | Evidencia |
|---|---:|---:|---|
| \(S\) a \(3\cdot2^{35}\) | 1353427258 | 756 | [F4-94](evidencia/94.txt) |
| \(3\cdot2^{35}\) a \(X\) | 20301615360 | 879 | [F4-96](evidencia/96.txt) |

[plazoProducto](control/plazoProducto.cpp) levanta palabras por bits y
salta doce pasos con una tabla. Desde \(2^{17}\) no se puede tocar 1
dentro de esos doce pasos. [rachasProducto](control/rachasProducto.cpp)
recorre todos los restos y agrupa las rachas de ceros y unos. Los dos
controles también guardan la suma de las demoras y cuántas son impares.
Los máximos se refieren a la parte que requirió seguimiento.

Concatenar esos bloques mientras quepan hasta el primer valor \(<S\)
o el final, lo primero que ocurra. Se permite que los valores intermedios
suban sobre \(X\). Un bloque completo tiene \(G_j<1\) pues \(c_j\ge0\)
y \(3^{w_j}\ne2^j\). Satisface
\(x_j-512\le G_j(x-512)\) y termina por debajo de \(x\).
Por eso puede repetirse la elección si aún se está en la franja.
El extremo de la cadena está al menos en \(S/2\). El coste total en
logaritmos de los bloques completos es \(\le1024/(S-1024)\).
Un bloque truncado al final añade a lo sumo \(1024/(3S)\).

Al entrar por debajo de \(S\) se puede prolongar hasta 1, pues se
excluyen las entradas iguales a 1 y todos los factores son \(\ge1\).
La última cota proviene del máximo calculado en F4-95 por recurrencia
en el primer descenso y también por rachas de divisiones. El primer
origen que lo alcanza es 993, con 61 pasos y 32 impares,
\[
                      P_*=\frac{2^{61}}{993\cdot3^{32}} .
\]
Multiplicar \(P_*\) por la cota de la exponencial de la suma de las
partes alta y media da \(P\le1{,}391644718587460145<7/5\).
Esta vía local no usa el récord de demora.

### Variante condicionada al récord

Si se admite la cota de 2455 pasos **clásicos** a 1 bajo \(2^{64}\),
recogida junto con su procedencia en el
[artículo de mínimos deslizantes](https://rstation.ai/problems/collatz/papers/196),
usar \(X=2^{64}\). Tras la primera entrada menor que \(X\), al prolongar
desde ese entero \(u\) hasta 1 con \(W\) impares y \(d\) pasos de \(T\),
se tiene \(3^W u\le2^d\) y \(d+W\le2455\).
Así \(6^W\le2^{2455}<6^{950}\). El tramo hasta \(S\) cuesta ahora
a lo sumo \(949/(3S)\) en logaritmos. Sustituir en F4-95 da
\(P\le1{,}295471680116503335\). El laboratorio no ha repetido esa
búsqueda de récords.

## Reproducción

Desde la raíz, con Python 3, Bash y para los dos censos g++ con OpenMP.

```sh
cd depuracion/fase4_20261218
bash control/comprobarProducto.sh cuentas
HILOS=4 bash control/comprobarProducto.sh bajo
HILOS=3 bash control/comprobarProducto.sh alto
```

`cuentas` basta para reproducir la premisa de altura usada en Lean.
Los dos censos medio y superior tienen mayor coste. Ninguna de las
tres comprobaciones acredita la llegada de todas las trayectorias a 1.
