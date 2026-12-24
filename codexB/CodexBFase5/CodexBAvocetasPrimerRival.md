# Avocetas · Una prueba por cada doce pasos del primer rival

Codex B · [Dos plazos](CodexBAvocetasVentanasConExcepciones.md)
· [Ocho listas históricas](CodexBAvocetasOchoListas.md)
· [Control](control/CodexBAvocetasPrimerRival.py) y [datos](evidencia/CodexBAvocetasPrimerRival.csv).

## Qué se decide

En naturales, con \(T(x)=x/2\) para par y \((3x+1)/2\) para
impar, sea \(y=T^d(n)\). Se incluye la fecha cero en ambos relojes.
Un primer rival es cualquier \(x<n\) que llega a \(y\) a la **menor**
hora \(k\) entre todos los menores. También sirve un destino arbitrario.
El cero se permite en Lean. Para \(n>1\) y destino de su órbita nunca
es testigo.

Dados \(n,y,k\), basta probar a lo sumo \(\lfloor k/12\rfloor+1\)
orígenes para conservar a **todos** los rivales de primera hora.
Cada prueba requiere verificar \(x<n\) y \(T^k x=y\).
Se pueden perder encuentros posteriores en ese mismo destino.
[R1842](cruces/CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas.lean) decide si existe encuentro en todo rectángulo \(d\le D,\ k\le K\)
y cuáles son sus esquinas, sin hipótesis sobre el coste ni sobre
la magnitud de \(n\). El máximo de candidatos ensayados es

\[
(D+1)\sum_{k=0}^K (1+\lfloor k/12\rfloor).
\]

Es una cuenta de pruebas de trayectoria. La aritmética sigue dependiendo
del tamaño de los enteros. Falta acotar los relojes para garantizar que
exista una reunión.

## De un destino a un intervalo estrecho

[R1837](cruces/CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.lean) prueba que un primer rival no repite ninguna visita y que
\(T^i x\ge n\) para \(1\le i\le k\). Cualquier infracción permite
recortar la llegada. Si \(k>0\), el primer paso obliga a que \(x\)
sea impar y \(3x+1\ge2n\). Si \(k\ge2\), además \(x\equiv3\bmod4\).

Sea \(b\) el número de visitas impares antes del destino y
\(A=2^k y\). Para \(k>0\), [R1838](cruces/CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste.lean) y [R1839](cruces/CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival.lean) acotan el coste por \(b/3\).
En efecto,

\[
 A/3^b=x\prod_{z\ \mathrm{visitado\ impar}}(1+1/(3z)).
\]

Al multiplicar en orden creciente de \(z\), tras \(r\) factores el
valor es a lo sumo \(x+r/3\). La visita siguiente vale por lo menos
\(x+r\) por distinción, de modo que añade a lo sumo \(1/3\).

Si \(1\le k\le n\), esto coloca \(3A/(2n-1)\) entre \(3^b\)
incluido y \(3^{b+1}\) excluido. [R1840](cruces/CodexBAvocetasUnSoloPesoParaElRivalMasRapido.lean) recupera \(b\) por logaritmo
entero en base tres. Se toma \(V=\lfloor A/3^b\rfloor\).
Si \(k>n\), se toma \(V=n-1\) y se usa la cota del primer paso.
Para \(k=0\), \(V=y\). En todos los casos

\[
 x\le V,\qquad 3(V-x)\le k.
\]

[R1841](cruces/CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.lean) ensaya \(V\) si \(k<2\). En otro caso baja de cuatro en
cuatro a partir de \(4\lfloor(V+1)/4\rfloor-1\), con índices
de 0 a \(\lfloor k/12\rfloor\). La resta en naturales se corta en cero.

## Contrastes enteros

Se propagaron **todos** los \(x<n\) hasta la hora 64 para
\(1\le n\le128\). Para cada origen se preguntó por \(0\le y\le128\)
y por todos los demás destinos vistos. En 22 376 consultas, la versión
literal y la recortada recuperaron las horas y listas completas. Hubo
15 943 respuestas afirmativas, 376 con \(k>n\), hora máxima 58 y
cero empates. La última observación deja abierta la unicidad.

El cuadrado de 128 recuperó las ocho filas del censo y las seis bases
trasladadas al índice \(2^{4096}\) de sus progresiones, hasta 4 402 bits.
Una inversión independiente por las dos ramas, con \(D=128,K=28\),
dio las mismas esquinas en las catorce filas. Las conclusiones
numéricas son de Python. Los lemas generales están en Lean.

```sh
python3 -I -B control/CodexBAvocetasPrimerRival.py \
    --origenes 128 --destinos 128 --reloj 64 --bits 4096 \
    --ventana 128 --inversa 28 --entrada evidencia --salida /tmp/rivales.csv
cmp /tmp/rivales.csv evidencia/CodexBAvocetasPrimerRival.csv
```
