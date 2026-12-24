# Avocetas · Una base para 1 512 primeras horas diferentes

Codex B · [Calendario](CodexBAvocetasHorasActivas.md)
· [Prueba numérica](control/CodexBAvocetasHorasActivas.py)
· [Horas y cambios](evidencia/CodexBAvocetasHorasActivas.csv).

Con el atajo \(T\) en naturales, sea \(A_K(n)\) la pregunta de si
algún \(x<n\) alcanza al **propio \(n\)** en \(0\le k\le K\).
Es el rectángulo de fecha propia cero. Un período eventual \(p\)
conserva la respuesta de \(n\) a \(n+p\) para todo \(n\) a partir
de algún umbral. El primer período se entiende positivo.

**Para cada \(0\le K\le4096\), el menor período eventual de
\(A_K\) es \(3^{m_{a(K)}}\)**. Aquí \(m_i\) es el menor entero con
\(3^{m_i}\ge2^i\), y \(a(K)\) es la última posición activa de 0 a
\(K\). A 4 096 pasos, \(a(K)=4095\) y se necesitan exactamente
2 584 tritos. El teorema general [R1866](cruces/CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.lean) está en Lean. Las premisas
finitas de esta aplicación se comprobaron con enteros en Python.

## La premisa que sirve para todas las horas

Para un horizonte \(H\), buscar un \(n>H2^H\) con dos propiedades.

1. Ningún menor llega a \(n\) hasta \(H\).
2. Para cada \(i+1\le H\) activo hay un \(u\) con \(T^i u=n\)
   y \(w_i(u)=m_{i+1}-1\), donde el peso cuenta visitas impares
   anteriores al destino.

En la definición `Base` de [R1863](cruces/CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.lean) basta negar la llegada por
pendiente. A fecha propia cero, ganar por pendiente implica proceder
de un menor porque \(3^{w_k(x)}>2^k\) y los sumandos son positivos.
[R1862](cruces/CodexBAvocetasElPrimerRivalDelPropioDestino.lean) prueba la recíproca con el umbral indicado. Si la primera
llegada tuviera \(3^{w_k(x)}<2^k\), la separación entera y [R1840](cruces/CodexBAvocetasUnSoloPesoParaElRivalMasRapido.lean)
darían \(3n\le k2^k\). Una igualdad de potencias en hora positiva
es imposible.

Escribamos \(b=w_i(u)\). Entre \(c=0,1,2\) hay uno y sólo uno para
el que \(u'=u+2^ic\) vale 2 módulo tres. Entonces

\[
 x=(2u'-1)/3,\qquad T^{i+1}x=n+3^b c.
\]

El peso \(b+1=m_{i+1}\) da pendiente superior a uno. Así \(c\ne0\)
por la primera propiedad. El nuevo destino difiere del viejo por un
múltiplo de \(3^b\), sin serlo de \(3^{b+1}\). Hasta \(i\), la reserva
de tritos de [R1848](cruces/CodexBAvocetasSoloCuentanLosTritosDelRetraso.lean) es a lo sumo \(b\). La respuesta negativa se
conserva por [R1850](cruces/CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.lean). Se estrena **exactamente** la hora \(i+1\)
por [R1864](cruces/CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas.lean). Si se suma dos veces la unidad de posición puede haber
acarreo en dígitos más altos. Sólo importa el cambio módulo \(3^{b+1}\).

## Por qué se obtiene el mínimo

Tomar \(i+1=a(K)\) si es positivo. La base sigue sin rival hasta
\(K\), pero el destino modificado ya tiene uno. El período
\(3^{b+1}\) de la comparación por pendiente vale desde cero por
[R1861](cruces/CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.lean). Si también hubiera un período eventual \(p\) no divisible
por \(3^{b+1}\), su máximo común divisor con \(3^{b+1}\) sería
período y dividiría \(3^b\), contradiciendo el cambio. [R1865](cruces/CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.lean)
demuestra el argumento abstracto y [R1866](cruces/CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.lean) lo transporta a reuniones
reales. Para \(K=0\) la respuesta es constante.

## Cómo se encontró la base

Poner \(f_i=\lfloor\log_3(2^i)\rfloor\) y \(a_0=0\). De \(i=1\)
a \(H\) calcular
\[
 a_i=2a_{i-1}+(f_i-f_{i-1})\,3^{f_{i-1}}.
\]
Con \(V=3^{f_H+1}\), tomar el menor \(y\ge0\) congruente con
\(2^{-H}a_H\) módulo \(V\), y \(n=y+V\max(2^{64},H+1)\).
El control reconstruye una rama inversa con pesos \(f_i\), comprueba
cada división, cada testigo por iteración directa y el calendario
por separado. No se supone que la primera propiedad se mantenga para
largos mayores.

Para la ausencia se usa [R1841](cruces/CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.lean). Por [R1862](cruces/CodexBAvocetasElPrimerRivalDelPropioDestino.lean), una primera llegada
sólo puede darse a una hora activa \(k\) con peso \(m_k\). Desde
\(v=\lfloor 2^k n/3^{m_k}\rfloor\) se recorre hasta
\(v-\lfloor m_k/3\rfloor\), usando [R1840](cruces/CodexBAvocetasUnSoloPesoParaElRivalMasRapido.lean) y el filtro de [R1837](cruces/CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.lean).
Para un testigo real de primera hora rige también el límite de
pendiente de [R1847](cruces/CodexBAvocetasElPrimerRivalDeLaComparacion.lean), pues sin llegada real más corta tampoco la hay
por pendiente. Se hicieron 163 035 ensayos y 1 329 907 pasos para
la base de 4 162 bits. Se cotejaron por inversión las horas hasta
28 y se contrastaron las 40 esquinas aplicables del censo de ocho
filas con el calendario.

```sh
python3 -I -B control/CodexBAvocetasHorasActivas.py \
    --reloj 4096 --inversa 28 \
    --historicas evidencia/CodexBAvocetasSeisEsquinas.csv \
    --salida /tmp/horas.csv
cmp /tmp/horas.csv evidencia/CodexBAvocetasHorasActivas.csv
```

Se decide una pregunta con plazo. Una respuesta negativa a fecha
propia cero permite tanto una reunión posterior como una reunión
en otra fecha propia.
