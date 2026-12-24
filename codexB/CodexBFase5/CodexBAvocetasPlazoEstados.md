# Avocetas · Las excepciones por falta de tiempo exigen más estados

Codex B · R1204–1210 · [Criterio de los estados](CodexBAvocetasEstados.md) ·
[El conteo por pendientes](CodexBAvocetasSeisParejas.md).

En altura \(d\) se leen los \(d\) bits de \(1\le i<2^d\) y se comparan
las entradas \(i+2^d p,\ p=0,1,2,3\). En el atajo \(T\) los pares
se dividen por dos y los impares pasan a \((3x+1)/2\), incluido 1.
Los dos relojes se eligen por separado entre 0 y el plazo inclusive.

## Dónde fracasa la búsqueda de una regla finita

Fijemos \(N\) y una fracción \(b/a\) con \(a>0\) y \(2^b<6^a\).
En toda altura suficientemente grande y para **cada** plazo

\[
                    d+4\le Q\le (b/a)d
\]

ningún autómata determinista de \(N\) estados lee exactamente el
mapa de aciertos de la pareja alta \(p=2,3\) con plazo \(Q\).
Vale aunque Collatz sea cierta y aunque se cambie el lector en cada
piso. También se excluye una regla que cumpla tan sólo dos condiciones.

* Acepta todos los aciertos de la pareja alta hasta \(d+4\).
* En cada columna positiva aceptada, **alguna** de las seis parejas
  se reúne antes o en \(Q\). La pareja puede variar de columna en columna.

En particular, los fallos a plazo \(d+t\) para \(t\ge4\) fijo requieren
un número de estados que tiende a infinito. La [repetición de cada
distancia fija al extremo](CodexBAvocetasPeriodoComun.md) se refiere
a variar la altura para una columna relativa. Aquí se pide describir
**todas las columnas de una altura** con el mismo lector. La cota
deja abiertos los plazos mayores, las excepciones definitivas y la
posibilidad de reconocerlas con pocos estados.

## Coste de cualquier bloque lleno

Sea \(r\le B,\ k=d-r,\ u<2^r\). Supongamos que en cada columna
positiva \(u2^k+j,\ 0\le j<2^k\) hay alguna pareja que se reúne
hasta \(Q\). Definamos

\[
            C=304(2Q+1)(B+4),\qquad v=2+\lfloor\log_2 C\rfloor .
\]

[R1206](cruces/CodexBAvocetasElCosteDeUnBloqueCompleto.lean) da, sin umbral de altura,

\[
            6^d < 6^{B+v}2^Q \le 6^B\,36\, C^3\,2^Q .
\]

Para verlo pongamos \(t=v-1\). Si \(6^k\ge6^{1+t}2^Q\), resulta
\(k=h+1+t,\ 2^Q\le6^h\) para algún \(h\ge0\). Reservamos las
\(2^t\) posiciones

\[
          (2u+1)2^t < m \le (2u+2)2^t.
\]

Por [R1204](cruces/CodexBAvocetasLaMitadDeCadaPrefijo.lean), la columna \(i=2^h m-1\) pertenece al prefijo y tiene
\(0<j<2^k\). Sea \(M=2^{r+1+t}\). Se cumple
\(16\le M,\ 2\le m\le M\) y \(4M+1<(m-1)3^{r+4}\), incluso si
\(u=0\). Esta última desigualdad usa \(m-1\ge2^t\).

El conteo de [R1151](cruces/CodexBAvocetasLasSeisParejasAisladas.lean) deja a lo sumo \(304(2Q+1)(r+4)\le C<2^t\)
posiciones sin garantía. En las demás, la distancia uno al extremo
del bloque tiene peso reflejado \(h\), con factor \(2^h3^h=6^h\).
Por [R1205](cruces/CodexBAvocetasUnaSeparacionDentroDelBloque.lean) alguna columna separa las seis parejas hasta \(Q\).
Esto contradice la hipótesis y prueba la primera desigualdad.
La segunda usa \(6^{\lfloor\log_2 C\rfloor}\le C^3\).

## Aplicación y comparación entera

[R1207](cruces/CodexBAvocetasLoQueDebeCubrirUnLector.lean) aplica el cambio de prefijo de [R1201](cruces/CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura.lean) a la racha de [R1195](cruces/CodexBAvocetasUnBloqueAlineadoEnCadaAltura.lean).
El resultado es un bloque como el anterior con \(B=4^N\). Por tanto
para \(N\) fijo es necesario
\(Q>d\log_2 6-O_N(\log d)\). Para leer esta última expresión basta
considerar \(Q\le3d\), pues para \(Q>3d\) ya se supera la pendiente.

[R1208](cruces/CodexBAvocetasSepararLaPendienteDelPolinomio.lean) y [R1209](cruces/CodexBAvocetasLasPendientesPorDebajoDeSeis.lean) prueban la comparación para todas las pendientes
racionales indicadas usando sólo enteros. Si \(2^{b+1}\le6^a\),
se toma \(n=\lfloor d/(2a)\rfloor\). La hipótesis \(aQ\le bd\)
da \(Q\le2b(n+1)\). El factor \(6^B\,36\,C^3\) está acotado por
una constante que depende de \(B,b\) multiplicada por \(n^3\).
Desde \(n=36\) se tiene \(n^3\le n^6\le2^n\). Para \(n\) grande
el producto con \(2^Q\) es a lo sumo \(2^{2(b+1)n}\le6^d\).
Si sólo sabemos \(2^b<6^a\), se multiplica la fracción arriba y
abajo por \(x=2^b\) y se usa \(2x^x\le(x+1)^x\).
[R1210](cruces/CodexBAvocetasNoBastanLosEstadosALosCuatroPasos.lean) concluye el resultado. La cota asintótica no pretende estimar
el primer piso de fallo de un lector concreto.

[Índice Lean](CodexBAvocetasIndice.md) · [Recibo](evidencia/CodexBCrucesFase5.txt).
