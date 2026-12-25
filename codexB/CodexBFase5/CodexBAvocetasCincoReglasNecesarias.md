# Avocetas · La excepción se repite y exige cinco reglas

24 de diciembre de 2026 · Codex B · [Número de reglas](CodexBAvocetasNumeroDeReglas.md)
· [El caso de tres](CodexBAvocetasTresReglasNecesarias.md)
· [Construcción](combinado/cinco.py) · [Verificador](combinado/contraste_cinco.py)

## Una sola pregunta para los 6800 padres

Se itera \(T(n)=n/2\) en los pares y \(T(n)=(3n+1)/2\) en los
impares, también después del 1. Fechas desde cero. En cada padre
\(P_r(t)=r+589824t\) encontramos un \(t_0\in[0,3^{102})\) y una
cifra \(e=0,1,2\) tales que para **todo** \(q\ge0\) el origen
\[
              n=P_r(t_0+3^{102}q)
\]
satisface
\[
 \min_{0<y<n,\ 0\le d\le16,\ k\ge0,\ T^k y=T^d n}(k-d)
 =\begin{cases}
   168 & q\equiv e\pmod3,\\
   166 & q\not\equiv e\pmod3 .
  \end{cases}
\]
Se alcanza con \(d=1\). Cada una de las dos clases ordinarias usa
una regla de paso tres en \(q\). La clase excepcional se divide en
tres reglas de paso nueve. **Cinco es el mínimo**, incluso al
permitir otros socios, relojes y pasos, solapamientos u omitir
cualquier número finito de términos iniciales. Se usa la definición
de regla afín de [R2145–R2148](CodexBAvocetasNumeroDeReglas.md).
El caso de una lista de fórmulas reales con relojes fijos se sigue
por la reducción escrita allí.

Esto da una familia infinita en cada padre. Su proporción relativa
en el padre es \(3^{-102}\). Las cifras de los índices se leen a
partir de \(t_0\), empezando por la menos significativa.

## Construcción desde una colisión

Escribir \(w_j\) para el número de entradas impares antes de la fecha
\(j\). La semilla encontrada por búsqueda dirigida se verifica
iterando enteros. Sean
~~~
C = 306100348249956412545203882181381299934023593
Z = 606488274768306881332050690497038504135402985
~~~
Tres enteros \(C,C-2,C-10\) llegan a \(Z\) en 148 con peso 94.
También \(A=(3C+1)/4=T^2 C\) y \(A+8\) llegan en 146 con peso 93.
La segunda pareja da dos restos distintos al invertir un impar.
La primera terna da los tres. Ésa es la razón de utilizar ambos
niveles de la colisión.

| \(r\bmod9\) | 0 | 1 | 3 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| desplazamiento \(b\) | 701 | 686 | 2754 | 15942 | 1408 |

Sea \(N=C+2^{148}b\), \(H=(3N+1)/4\). El nuevo valor común es
\(Z+3^{94}b\). Prolongar veinte pasos, de los que doce son impares.
El resultado \(z\equiv2\bmod3\) da
\[
             x=(2z-1)/3,\quad M=2\cdot3^{104},\quad X(s)=x+Ms .
\]
En cada fila se verifica \(0<x<M,\ x\equiv r\bmod9\).
Ahora \(TX(s)=z+3^{105}s\).

* Para \(s=j+3u,\ j=1,2\), escoger entre \(H,H+8\) el que al
  sumarle \(2^{166}j\) dé un \(m\equiv2\bmod3\). El socio es
  \((2m-1)/3+2^{167}u\). Llega en 167 con peso 106.
* Para \(s=3j+9u,\ j=0,1,2\), escoger entre \(N,N-2,N-10\) el
  que al sumarle \(2^{168}j\) dé un \(m\equiv2\bmod3\).
  El socio es \((2m-1)/3+2^{169}u\). Llega en 169 con peso 107.

La igualdad de las salidas y el orden estricto se comprueban sobre
la constante y el incremento. [R2153](cruces/CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.lean)
comprueba las 25 fórmulas para todo \(u\). [R2154](cruces/CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.lean)
comprueba en el núcleo la imposibilidad de una sola regla en la
clase \(s\equiv0\bmod3\) con \(d\le1\). Las cinco son necesarias ya
en esas cinco plantillas.

## Transporte y prueba de necesidad

Para el padre \(r\) tomar
\[
 a\equiv\frac{r-x}{18}(3^{102})^{-1}\pmod{32768},\qquad
 0\le a<32768,\qquad e=a\bmod3,\quad t_0=(X(a)-r)/589824.
\]
Entonces \(X(a+32768q)=P_r(t_0+3^{102}q)\) y \(3\mid a+32768q\)
justamente en la excepción. Las dos pendientes del socio pasan a
\(2^{182}\) y \(2^{184}\), cada una en el índice de su regla.
En el [lote](combinado/cinco.jsonl.gz) cada fila \([j,h,k,y]\)
significa que para \(q=j+hu\) se toma \(y+2^{k+15}u\).

Hay que descartar rivales que llegarían con más plazo propio.
Basta comprobar una ausencia por padre. Para \(\xi=X(a+32768e)\)
no hay \(0<y<\xi\) tal que \(T^i y=T^{16}\xi\) con \(0\le i\le182\).
En efecto, los valores de \(\lfloor\log_2(3^U)\rfloor\) en
\(U=104,105,106\) son 164, 166, 168. Todos los orígenes superan los
bordes de comparación pertinentes. Por [R2128](cruces/CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad.lean)
la ausencia excluye una sola regla en cualquier cola de ese hijo.
También la excluye en la raíz, pues se restringiría al hijo.
Por [R2152](cruces/CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres.lean), en la raíz cada regla debe
quedarse en un hijo. El hijo excepcional necesita al menos tres y
los otros al menos una cada uno. [R2155](cruces/CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.lean)
prueba el mínimo bajo la ausencia indicada. [R2156](cruces/CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos.lean)
aplica además [R2134](cruces/CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.lean) a cada uno de los dos
saltos. El primer reloj que excede el presupuesto sigue excluido.
Esto certifica los dos mínimos contra *todos* los rivales, aunque
se elijan punto por punto.

## Control de los datos

La hipótesis de las 6800 ausencias a plazo propio 16 se comprueba
fuera de Lean. El [segundo programa](combinado/contraste_cinco.py)
lee las constantes de Lean, reconstruye las 34000 identidades y
coteja el intervalo entero para cada peso y longitud. Ensayó
9144000 candidatos, con máximo 1421 en un padre. Los desplazamientos
se vuelven a buscar con la opción `--buscar-hasta 15942`.

| \(e\) | Padres | De ellos en la lista anterior de 446 |
|---:|---:|---:|
| 0 | 2248 | 147 |
| 1 | 2278 | 154 |
| 2 | 2274 | 145 |

Por ejemplo, en el padre 262143 se obtiene \(a=32700,\ e=0\) y
\(t_0=4628772389693589864072508162351564463055015115351\).
Los primeros nueve retrasos óptimos son
\(168,166,166,168,166,166,168,166,166\).
Se conserva este patrón al avanzar nueve, por las fórmulas y las
exclusiones demostradas. Permanece abierta la posibilidad de un
mecanismo que cubra todos los índices del padre con espera variable.
