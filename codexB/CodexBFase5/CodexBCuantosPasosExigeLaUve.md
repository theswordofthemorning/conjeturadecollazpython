# Cuántos pasos exige el tamaño de la V

Codex B · 23 de diciembre de 2026 · R595–602 · [Inicio](README.md) ·
[Los récords](CodexBLaMarcaDeLosRecords.md) · [El objetivo](CodexBUnVecinoBajoLaUve.md)

**Demostrado en Lean.** Fijar un radio R. Hay primeras V y de la
clase de 1, tan grandes como se quiera, con la propiedad siguiente.
Para cada entero x a distancia a lo sumo R de \(\lfloor y/9\rfloor\),
si \(T^d x=T^k y\), escribir

\[
 L=\lfloor\log_2 y\rfloor,\qquad D=\max(d,k),\qquad
 C_R=\lfloor\log_2(90(R+2))\rfloor .
\]

El atajo T cuenta como un paso la operación \((3x+1)/2\) en un impar.

| Relojes | Cota necesaria |
| --- | --- |
| d y k iguales | \(L\le d+3\) |
| \(k\le d\) | \(L\le d+4\) |
| Sin restricción | \(L\le D+\lceil24\max(k-d,0)/65\rceil+C_R\) |

En particular \(65L\le89D+65C_R+64\). A radio fijo, el término
principal de esta cota inferior para D es \(65L/89\), cerca del
73 % de L. Es una cota sobre fechas de una reunión. Una regla que
identifique la clase por otro camino podría usar menos trabajo.

Las V se obtienen a partir de récords, en raíz → cualquiera de los
6800 padres → cualquier subfamilia a b bits y h tritos. Se elige
\(y\ge117(R+1)\). Toda la ventana cae en la franja de R588.

**Alcance.** Queda abierto si siempre hay al menos un vecino de la
clase de 1. [R594](CodexBTodosDespuesDelCorte.md) garantiza ventanas
donde todos se reúnen y el plazo excede un valor prefijado. R602
controla el plazo en función de y sobre las V de récord. Son dos
construcciones distintas.

## De dónde sale el 65/89

Poner \(a=w_d(x)\) y \(b=w_k(y)\), los números de pasos impares.
R599 da la desigualdad

\[
 3^a x\le2^dT^d x<2^d(T^d x+1)\le3^a(x+2^{d-a}).
\]

Para la última cota se usa inducción. En un paso impar,
\(2(Tz+1)=3(z+1)\), exactamente el factor que añade el peso.
En uno par, \(2(Tz+1)=z+2\), y el incremento adicional se absorbe
al aumentar en uno el número de pasos pares. Ésta es la mejora sobre
R595–598, que usaban \(2^d\) en lugar de \(2^{d-a}\) y daban
\(L\le D+|k-d|+C_R\).

Reducir la fracción

\[
 \frac AB=\frac{2^k3^a}{2^d3^b},\qquad
 A=2^{(k-d)_+}3^{(a-b)_+},\quad B=2^{(d-k)_+}3^{(b-a)_+}.
\]

Una cita implica
\(Ax<B(y+2^{k-b})\) y \(By<A(x+2^{d-a})\).
[R590](cruces/CodexBLaProgresionNoPuedeAcompanarAlRecord.lean)
excluye \(A=9B\).

### Cuando el reloj de la V no supera al de x

Si \(k=d\), R588 da \(a\le b+1\). Como \(y\ge6x\), la segunda
desigualdad obliga a \(x<2^d\). Si \(k<d\), se tiene
\(2(a-b)+k-d<4\), de donde \(2A\le9B\) usando \(3\le2^2\).
Por tanto \(2y<9(x+2^d)\), y \(x<3\cdot2^d\). En ambos casos
\(y\le10x\), lo que da las dos primeras filas.

### Cuando el reloj de la V es mayor

Si \(x<2^d\) ya basta. En caso contrario \(x+2^{d-a}\le2x\le y\),
así que \(B<A\) y \(B\le2^{k-d}\).

- Si \(A<9B\), la diferencia entera \(9B-A\) vale al menos uno.
  Como \(9x\le y+9R\), resulta \(x<B(9R+9\cdot2^{d-a})\).
- Si \(A>9B\), se usa \(y\le9x+9(R+1)\). Análogamente
  \(x<B(9(R+1)+2^{k-b})\).

En la primera línea \(B2^{d-a}\le2^k\). En la segunda,
\(B\le3^b\) y \(3^{41}\le2^{65}\) dan
\[
 B^{65}=B^{41}B^{24}\le 2^{65b+24(k-d)}.
\]
Así \(B2^{k-b}\le2^{k+\lceil24(k-d)/65\rceil}\).
Las dos líneas llevan a \(y<90(R+2)2^{k+\lceil24(k-d)/65\rceil}\).
La última fila se obtiene tomando logaritmos enteros.

## Control finito

**Recuento exacto.** Para n hasta 100000, radio 10 y la restricción
de tamaño anterior quedan 21 récords. Se comprobaron 441 pares y
10529 lugares comunes, contando los puntos del ciclo una vez por
par y usando sus fechas de primera visita. Para \(y=118187\), la
cota universal redondeada hacia arriba sólo obliga a 4 pasos. El
mejor plazo real en esa ventana es 206. El vecino 13121 llega al
20 en 27 pasos y la V en 206. La diferencia deja margen para mejorar
el argumento. [Código](control/CodexBPlazoEnBits.py) y
[tabla](evidencia/CodexBPlazoEnBits.txt).

## Archivos de prueba

- [R595, cotas para la razón](cruces/CodexBLaDesigualdadDeDosRecorridos.lean).
- [R596, separación entera](cruces/CodexBSepararPendientesCercanas.lean).
- [R597, el precio del desfase](cruces/CodexBElPrecioDeAlejarLosDosRelojes.lean).
- [R598, primera cota binaria](cruces/CodexBAlMenosMediaLongitudDelNumero.lean).
- [R599, error por pasos pares](cruces/CodexBElErrorDependeDeLosPares.lean).
- [R600, el vecino tarda tanto o más](cruces/CodexBElRelojDelVecinoNoSePuedeAdelantar.lean).
- [R601, producto con el denominador](cruces/CodexBElCostoRealDeSepararLosRelojes.lean).
- [R602, la cota de 65/89](cruces/CodexBMasDeSieteDecimasDeLaLongitud.lean).
