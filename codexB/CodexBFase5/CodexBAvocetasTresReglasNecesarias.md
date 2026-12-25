# Avocetas · Tres reglas necesarias en cada padre

24 de diciembre de 2026 · Codex B · [La decisión general](CodexBAvocetasNumeroDeReglas.md)
· [Los primeros 6800 mapas](CodexBAvocetasFronteraFinita.md) ·
[Reproducción](combinado/README.md).

## El resultado

\(T\) divide al par por dos y lleva al impar a \((3x+1)/2\),
continuando tras el 1. \(w_d\) cuenta impares de entrada en los
primeros \(d\) pasos. Los relojes parten de cero.

Para cada uno de los [6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt)
\(r\), hay un \(0\le t_0<3^{50}\) con la siguiente propiedad.
Escribir
\[
  P(q)=r+589824(t_0+3^{50}q),\qquad q\ge0.
\]
En \(q=j+3m,\ j=0,1,2\), existen tres enteros \(y_j\) tales que
\[
  Y(j+3m)=y_j+2^{100}m,\quad 0<Y(q)<P(q),
  \qquad T^{85}Y(q)=T P(q).
\]
**Para cada miembro** el mínimo de \(k-d\) entre todas las citas
\(T^ky=T^dP(q)\) con \(0<y<P(q),\ d\le16\) es **84**.

En cualquier subprogresión \(q=u+bv\) con \(u\ge0,\ b>0\), hay
una fórmula afín única en \(v\) con fechas fijas, fecha propia
hasta 16 y reloj del socio libre, **si y sólo si \(3\mid b\)**.
Por tanto, para cubrir todos los índices o cualquier cola hacen
falta exactamente tres reglas. Aun eligiendo dos pasos y relojes
diferentes, queda sin cubrir toda una clase módulo tres. La
[prueba del problema general](CodexBAvocetasNumeroDeReglas.md)
extiende el mínimo a una lista de funciones afines reales de uso
selectivo y fechas fijas.

El alcance es una clase de 50 tritos de \(t\) por padre. La propiedad
se da también en los 446 de F4-362. No se ha dado por resuelto ningún
padre ni se atribuye a estas fórmulas un descuento en el recuento
anterior.

**Ejemplo del peor padre de F4-362.** En \(r=262143\) se puede tomar

\[
\begin{aligned}
 t_0&=337198438675955042420004,\\
 y_0&=198472861284888157003851525787,\\
 y_1&=621023061360964624169419260911,\\
 y_2&=1043573261437041091334986996039.
\end{aligned}
\]

## Las cinco plantillas

Definir \(X_i(s)=x_i+2\cdot3^{52}s\) y
\(Y_i(j+3m)=v_{ij}+2^{85}m\). Las constantes de la siguiente
tabla y las quince semillas están en [R2142](cruces/CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.lean).
La columna \(a_0\) reconstruye el hallazgo a partir de las dos ternas
de más abajo.

| \(i\) | \(x_i\bmod9\) | \(x_i\) | \(h\) | \(a_0\) |
|---:|---:|---:|---:|---:|
| 0 | 0 | 2709179431049452604458977 | 41 | 1844133436003 |
| 1 | 1 | 7601263117159057858713475 | 41 | 5174165767523 |
| 2 | 3 | 1656473286451202406043347 | 42 | 563779153639 |
| 3 | 6 | 9759114913648101204335793 | 42 | 3321505750375 |
| 4 | 7 | 10469093186673458842712389 | 42 | 3563146200084 |

En cada semilla el peso del reloj 85 es 54. El origen es impar.
El incremento al llevar ambas fórmulas al destino, al pasar de \(s\)
a \(s+3\), es \(3^{54}\). Como \(2^{84}<3^{53}\), la desigualdad
estricta del socio menor en la constante se mantiene siempre.
[R2142](cruces/CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.lean) verifica las quince igualdades, los
pesos, las desigualdades y la elevación a todo índice. [R2143](cruces/CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas.lean)
verifica en el núcleo las cinco ausencias hasta el reloj 83
en \(T x_i\). Por R2134 llega la exclusión hasta 84, para cada
miembro de las cinco progresiones y plazo propio uno.

Hay 1360 padres de cada uno de esos cinco restos. Para cada padre
elegir su \(i\) y el entero
\[
  a=\frac{r-x_i}{18}(3^{50})^{-1}\bmod 32768,\qquad 0\le a<32768.
\]
La división es exacta y el inverso se toma módulo 32768. Entonces
\(X_i(a)\equiv r\bmod589824\) y \(0<X_i(a)<2^{16}3^{52}\).
Por tanto \(t_0=(X_i(a)-r)/589824\) es el representante indicado.
Poner \(s=a+32768q\). Cada una de las tres semillas del padre es
\(y_j=Y_i(a+32768j)\).

Para pasar al plazo propio 16 hay que verificar de nuevo la ausencia,
ahora de toda llegada desde un positivo menor al destino
\(T^{16}X_i(a)\) con reloj \(\le98\). Se tiene
\(2^{82}<3^{52}<2^{83}\). [R2128](cruces/CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad.lean)
descarta la regla única también en cualquier cola de esa clase.
[R2134](cruces/CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.lean) extiende la ausencia hasta 99 inclusive.
Toda cita anterior se prolonga a fecha 16 con reloj \(16+k-d\).
Por tanto \(k-d\ge84\). Las tres fórmulas alcanzan el mínimo.
El paso de una subregla debe ser múltiplo de tres por
[R2136](cruces/CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres.lean), y si lo es basta restringir una de las
tres fórmulas. [R2144](cruces/CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.lean) formaliza todas estas
consecuencias **bajo la hipótesis del corte en 98**.

**Cálculo exacto externo.** [El generador](combinado/plantillas.py)
fija la longitud del visitante y busca su peso. [El contraste](combinado/contraste_plantillas.py)
lee las semillas de Lean, fija el peso, enumera las longitudes y
comprueba 2 743 852 candidatos enteros, a lo sumo 437 por padre.
Comprueba además las 20 400 igualdades de constantes y pendientes.
Se usan [los intervalos demostrados](cruces/CodexBAvocetasElIntervaloPasaAlNucleo.lean). Ambos
programas confirman las 6800 ausencias. La tabla de 6800 **no** se
ha evaluado entera en el núcleo. Los [datos por padre](combinado/plantillas.jsonl.gz)
conservan las tres semillas, el índice y el destino.

## Cómo se llegó a las plantillas

La primera [frontera](CodexBAvocetasFronteraFinita.md) sugiere
una conjetura demasiado fuerte. En los 6800 mínimos elegidos,
cuando todos tienen socio hasta el plazo propio, basta una regla.
Se cambió el centro manteniendo el padre. La idea fue construir
tres antecesores con el mismo precio que dieran acceso a las tres
cifras ternarias siguientes.

Sea \(T^h(c+i)=Z,\ w_h(c+i)=p\) para \(i=0,2,4\). En los traslados
por \(2^h t\) el destino se traslada por \(3^p t\).
Precisamente uno de \(c+i+2^h t\) vale 2 módulo tres. Invertir
en él un paso impar da
\[
                y=\frac{2(c+i+2^h t)-1}{3}.
\]
Esto produce una fórmula por cifra ternaria, con reloj \(h+1\).
Se busca un origen que también llegue al destino con menor peso.
Hay que comprobar la desigualdad estricta y descartar rivales
anteriores. Compartir el destino es sólo la primera condición.

| \(h\) | \(p\) | \(c\) | \(Z\) | Resultado |
|---:|---:|---:|---:|---|
| 38 | 24 | 144315000295 | 148279718423 | Otro antecesor de peso 6 llega en 8 desde 52070792751 y supera el margen \(3/2\) |
| 41 | 26 | 1846426772967 | 2134297173476 | Primer ejemplo completo, padre 424603 |
| 42 | 27 | 4328384636391 | 7504813538018 | Segundo ejemplo, 264 padres al fijar 16 bits |

En el primero que sirve,
\(X=1247745374875+2^{23}3^{11}t\). Hasta fecha 23 el mínimo
de \(k-d\) es 19. Las tres semillas son 1230951181979,
2696966685679 y 4162982189383. Se les añade \(2^{42}\lfloor t/3\rfloor\).
El socio alcanza a \(X\) en fechas 42 y 23. El árbol inverso
[R2133](cruces/CodexBAvocetasElArbolSeDetienePorAltura.lean) recorta una rama con \(i\)
pasos pendientes en el sitio \(z\) cuando \(2^i(z+1)>3^iX\).
La ausencia inicial hasta 40 usa 4715 nodos.
[R2135](cruces/CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte.lean), [R2137](cruces/CodexBAvocetasTresReglasYUnMismoParDeRelojes.lean) y
[R2138](cruces/CodexBAvocetasDosSubprogresionesSiempreDejanUnResto.lean) dan la prueba completa en Lean.

En el segundo, \(X=2964864607611+2^5\cdot3^{23}t\).
El encuentro ocurre en 5 y 43. Las tres semillas son
2885589757595, 5817620764999 y 8749651772399 y se añade
\(2^{43}\lfloor t/3\rfloor\). Fijar \(t=a+2048q\) da 2048
clases. Las 264 que caen en un padre son exactamente las que
carecen de rival en \(T^{16}X(a)\) hasta 52. En cada una son
necesarias tres reglas, el retraso óptimo es 38 y nueve de esos
padres están entre los 446. [R2139](cruces/CodexBAvocetasLaSegundaTernaSeReuneEnCinco.lean) y
[R2140](cruces/CodexBAvocetasDosReglasFaltanTambienALosDieciseis.lean) prueban la identidad, la reducción al
corte y el caso explícito del padre 51963, \(a=4\).
[El árbol](combinado/ternas.py) usó 5 732 681 nodos entre el
ejemplo de 23 y las 264 clases. [El segundo programa](combinado/contraste_ternas.py)
revisa además las 1784 clases restantes por intervalos.

Finalmente se prolongó cada terna hasta 84 pasos y 53 impares.
El objetivo era que \(2^{84}/3^{53}\) quedase justo por debajo de
uno y que el último destino \(Z'\) admitiera \(x_i=(2Z'-1)/3\).
Se prueban palabras de \(84-h\) bits y \(53-p\) impares. La
paridad determina un único \(0\le a_0<2^{84-h}\) en \(Z+3^p a_0\).
Después se cambia \(c\) por \(c+2^h a_0\) y se usa la misma
inversión de las tres entradas, ahora con \(h=84\). Se exige el
corte en todos los padres del mismo resto, no sólo en la plantilla.
Los ensayos elegidos son 160, 317, 437, 1234 y 3341 desde cero.

### Búsqueda de las ternas originales

En [busca_ternas.py](combinado/busca_ternas.py) se siguen
simultáneamente las entradas \(n,n+2,n+4\). Si tras \(j\)
pasos los valores son \(A,B,C\) y sus pesos \(a,b,c'\), se guardan
esos pesos y
\[
 \Delta=3^{m-b}B-3^{m-a}A,\quad m=\max(a,b),
\]
y la diferencia análoga con \(C\). Dada la primera paridad \(u\),
la segunda es \(v=(\Delta+u)\bmod2\). Con
\(M=\max(a+u,b+v)\), la diferencia siguiente es
\[
 \frac{3^{M-m}\Delta+v3^{M-b-v}-u3^{M-a-u}}2 .
\]
Se reconstruye una entrada por la fórmula afín de su palabra
binaria al coincidir los tres pesos y anularse ambas diferencias.
Se limita la amplitud, se exige un margen a los prefijos y se guarda
una sola palabra por estado. El buscador es heurístico. Los testigos
y sus exclusiones son verificables sin completitud de la búsqueda.
