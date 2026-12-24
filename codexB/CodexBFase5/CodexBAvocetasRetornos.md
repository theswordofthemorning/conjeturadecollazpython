# Avocetas · Tres plazos para un intervalo de fases

Codex B · R1696–1708 · [El plazo óptimo](CodexBAvocetasTechoDelRetorno.md)
· [Aplicación a dos ramas](CodexBAvocetasRazonDos.md)
· [Control entero](control/CodexBAvocetasRetornos.py).

Para \(i\ge0\) tomamos \(m_i=\min\{w:2^i\le3^w\}\) y
\(R_i=2^i/3^{m_i}\). Las fases pertenecen a \((1/3,1]\).
Interesa saber cuándo vuelven a un intervalo racional
\((\alpha,\beta]\) contenido en ese dominio. La convención de los
extremos importa, incluso para la fase inicial \(R_0=1\).

En coordenadas logarítmicas se trata de la rotación por
\(\log_3 2\) módulo uno. Los tres plazos de retorno de una rotación
irracional son un resultado clásico de
[N. B. Slater (1967)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/gaps-and-steps-for-the-sequence-n-mod-1/D03A3F36A89E9E89D3F168CF855A0F73).
Véase también la formulación en términos de regresos en
[Abud y colaboradores](https://web.if.usp.br/controle/sites/portal.if.usp.br.ifusp/files/Abud%20Physics%20D%202015.pdf#page=2).
La demostración de este caso en Lean usa únicamente productos y
cocientes de potencias. Da un certificado de cuatro enteros que se
puede aplicar a las palabras de paridad y a las familias de copias.

## Construcción

Sea \(W=\beta/\alpha\). Se buscan \(a,r,b,s\) naturales con
\[
 as-br=1,\quad P=2^a/3^r>1,\quad Q=3^s/2^b>1,\qquad
 \max(P,Q)<W\le PQ .
\]
Arrancar en \((1,0,1,1)\). Mientras \(\max(P,Q)\ge W\), sumar
al par de la razón mayor el par de la menor. Así la mayor se
divide por la menor y el producto nuevo es la antigua mayor.
El determinante se conserva por [R1410](cruces/CodexBAvocetasDosFraccionesConsecutivas.lean). Las razones nunca son
iguales porque una igualdad exigiría \(2^{a+b}=3^{r+s}\).

Por [R1696](cruces/CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.lean) y [R1697](cruces/CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.lean), el cociente \(2^j/3^w\) tiene una sola
normalización en \((1/3,1]\). Las fases en fechas distintas
son distintas. [R1698](cruces/CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos.lean) prueba \(P^bQ^a=3\).
Tomar \(k\) con \(W^k>3\). Si \(P\ge W\), resulta \(b<k\) y,
por la diferencia entre enteros,
\(Q\ge1+2^{-k}\). Si \(Q\ge W\), se intercambian los papeles.
Eligiendo \(l\) con \((1+2^{-k})^l>3\), en ambos casos
\(a+b<k+l\) por [R1699](cruces/CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.lean). Como la suma de los plazos crece en
cada paso, el procedimiento termina. [R1700](cruces/CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo.lean) formaliza la existencia
y [R1702](cruces/CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno.lean) la aplica al intervalo.

## Primer regreso

Sea \(x=R_i\in(\alpha,\beta]\). El próximo índice es \(i+j\).
El certificado determina \(j\) y la fase de llegada.

| Banda | \(j\) | \(R_{i+j}\) |
|---|---:|---:|
| \(\alpha<x\le\beta/P\) | \(a\) | \(Px\) |
| \(\alpha Q<x\le\beta\) | \(b\) | \(x/Q\) |
| \(\beta/P<x\le\alpha Q\) | \(a+b\) | \(Px/Q\) |

En efecto, cualquier regreso anterior a \(a+b\) con multiplicador
mayor que uno da por [R1412](cruces/CodexBAvocetasRestarLosDosExtremos.lean) y [R1701](cruces/CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas.lean)
\[
 R_{i+j}/x=P^{A+1}Q^B,\quad j+bB=a(A+1).
\]
El cociente es estrictamente menor que \(W\le PQ\), de modo que
\(B=0\), \(a\le j\) y \(Px\le\beta\). Si el multiplicador es
menor que uno se aplica el argumento al inverso y se obtiene
\(b\le j\) y \(\alpha Q<x\). Así se excluyen regresos anteriores
en [R1703](cruces/CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos.lean). [R1704](cruces/CodexBAvocetasLasTresFormasDeVolverAlIntervalo.lean) verifica las tres llegadas y [R1705](cruces/CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos.lean) el primer
regreso y su unicidad.

## También hay una primera visita

Por [R1706](cruces/CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita.lean) basta tomar el menor \(n\ge0\) con \(Q^{-n}\le\beta\).
Como \(Q<W\), se tiene \(\alpha<Q^{-n}\) y la fecha \(bn\) sirve.
A partir de una visita con índice al menos \(a+b\), [R1707](cruces/CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos.lean) permite
retroceder \(a,b\) o \(a+b\) hasta otra visita. Por tanto toda
ventana de \(a+b\) posiciones contiene una visita, desde la
ventana que empieza en cero, por [R1708](cruces/CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.lean). El [plazo óptimo](CodexBAvocetasTechoDelRetorno.md)
puede ser menor cuando las dos divisiones del intervalo coinciden.

Las fases recorren infinitos valores. El certificado da una lista
finita de plazos y una regla de comparación para elegir entre ellos.
No implica que se repita periódicamente la secuencia de plazos.
