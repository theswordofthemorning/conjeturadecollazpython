# Avocetas · Una obstrucción al amarre en dos escalas

Codex B · R1132–1145 · [Rachas de ocho y nueve](CodexBAvocetasRachasDeOchoYNueve.md) ·
[Período común](CodexBAvocetasPeriodoComun.md).

Fijamos \(L\ge0\). En la línea binaria de altura \(d\) hay columnas
\(1\le i<2^d\) y cuatro ramas \(X_p=2^dp+i\), \(0\le p\le3\).
Cada reloj puede tomar cualquier valor de 0 a \(q\) en el atajo
\(T(x)=x/2\) para pares, \(T(x)=(3x+1)/2\) para impares, incluido 1.
El tablero de [R653](cruces/CodexBAvocetasCobertura.lean) pide una columna con dos parejas reunidas en cada
tramo de \(L+1\) columnas.

**Resultado.** Existe \(H=H(L)\) tal que, si \(d\ge4H+116\) y
\(2^{58}3^H d^6 2^q\le6^d\), hay un tramo entero donde en cada
columna la rama cero queda aislada de las otras tres hasta \(q\).
Por lo tanto, todo tablero cubierto a esa altura exige \(q>d\) y

\[
  q>d\log_2 6-6\log_2 d-58-H\log_2 3 .
\]

La formulación entera está en [R1145](cruces/CodexBAvocetasElPlazoQueNecesitaElAmarre.lean). La desigualdad con logaritmos
es su lectura por monotonía. El coeficiente es \(2,5849625\ldots\).
Vale para cada altura suficientemente grande, aun si se escogen las
alturas más favorables. La prueba permite que el plazo crezca más
rápido. No proporciona una cota superior.

## Un encuentro fuerza dos potencias casi proporcionales

Escribimos \(d=b+s,\ B=2^s,\ q=d+t\) con \(B\ge4,\ t\ge0\).
Tomamos la columna a distancia \(2^b+e\) del borde \(2^d\).
Sus ramas son \(2^b c_p-e\), donde \(c_p=B(p+1)-1\).
Usamos el reflejo \(S\) de [R1102–1118](CodexBAvocetasPeriodicidad.md),
con signo menos en los impares. Denotamos por \(M_b(e)\) la potencia
de tres cuyo exponente es el número de impares de \(e,Se,\ldots,S^{b-1}e\).

Si \(16e\le2^b\) y \(16\cdot2^{s+t}\le M_b(e)\), en cualquier reloj
\(h\le q\), con \(a\) impares previos de la rama, vale

\[
 \left|\frac{2^h T^h X_p}{2^b3^a}-c_p\right|\le\frac1{16}.
\]

Hasta \(b\) se descuenta el reflejo mediante \(2^h S^h e\le M_h(e)e\).
Después de \(b\), el descuento ya está fijado y la contribución nueva
es positiva. Por [R1120](cruces/CodexBAvocetasUnSextoDelFactor.lean), para \(n=h-b\), entrada \(y=T^b X_p\) y \(v\)
impares adicionales, \(0\le 2^nT^n y-3^vy\le2^n3^v/6\).
Cada error por separado tiene tamaño a lo sumo \(1/16\) y sus signos
son opuestos. Véanse [R1132](cruces/CodexBAvocetasUnaColumnaJuntoAUnaFraccion.lean) y [R1133](cruces/CodexBAvocetasMedirCualquierReloj.lean).

Una reunión entre las ramas 0 y \(p>0\) en relojes \(i,j\), de pesos
\(a,c\), obliga a que \(U=2^j3^a,\ V=(p+1)2^i3^c\) satisfagan

\[
 V<U,\qquad V\le4B(U-V),\qquad B(U-V)\le2V .
\]

Se multiplican las dos estimaciones por el denominador común y se
usa \(2\le p+1\le4\) en [R1134](cruces/CodexBAvocetasLaSeparacionDeLosDosFactores.lean) y [R1135](cruces/CodexBAvocetasLosExponentesDeUnaCita.lean). Como \(p+1\) sólo tiene
factores 2 y 3, al tomar el logaritmo natural en [R1136](cruces/CodexBAvocetasDosLogaritmosEnUnaFranja.lean) resulta

\[
 \lambda=u\log 2+v\log 3,\quad u,v\in\mathbb Z,\quad
 |u|\le D=q+2,\quad \frac1{8B}\le\lambda\le\frac2B.
\]

## La misma elección sirve para todos los sufijos

Supongamos \(32D\le B\) y que también hay una solución \(\mu\), de
exponentes \(u',v'\), para \(B^2\). Entonces \(D\mu<\lambda\) y
\(16D\max(\lambda,\mu)\le1\). Por \(\log 3>1/2\) se tiene \(u'\ne0\).
Esto lleva a la contradicción

\[
 0<|u'\lambda-u\mu|=|u'v-uv'|\log 3\le1/8 .
\]

El determinante es entero. La desigualdad estricta usa
\(|u'|\lambda\ge\lambda>D\mu\ge|u|\mu\). [R1137](cruces/CodexBAvocetasElDeterminanteDeDosEscalas.lean) y [R1138](cruces/CodexBAvocetasUnaDeLasDosFranjasEstaVacia.lean) no necesitan
una medida de irracionalidad externa.

Elegimos \(r\) entre \(s,2s\) en la escala sin solución. La elección
sirve simultáneamente para todo \(e\) con
\(16e\le 2^{d-2s}\) y \(16\cdot2^{2s+t}\le M_{d-2s}(e)\).
La distancia al extremo es ahora \(2^{d-r}+e\). Para obtener un tramo
ascendente se toman \(e,e-1,\ldots,e-L\) con \(L<e\) en [R1139](cruces/CodexBAvocetasLaMismaEscalaParaTodaLaRacha.lean) y [R1140](cruces/CodexBAvocetasUnTramoSinParejaParaElCero.lean).

## Dos maneras de pagar el plazo

Se puede elegir \(32D\le2^s\le64D\). Con \(e=L+1\) y la desigualdad
\(2^b\le M_b(k)k\) para \(k>0\), basta

\[
 16(64D)^4 2^t (L+1)\le 2^d.
\]

Así [R1141](cruces/CodexBAvocetasUnHuecoDeLargoExponencial.lean) da tramos de longitud exponencial, por ejemplo con \(t\) fijo.

Para mantener \(L\) fijo y prolongar el plazo, [R1099](cruces/CodexBAvocetasElegirLaFaseEnCadaAltura.lean) da una semilla de
\(L+1\) entradas consecutivas de peso \(W\) y salida \(3^W-1\) a altura
\(H\). A cada entrada \(i\) le corresponde \(k=2^H-i\) con \(S^H k=1\).
El reflejo sigue en 1 y suma un impar a cada paso. Por [R1142](cruces/CodexBAvocetasLosUnosDetrasDelHueco.lean),
\(M_b(k)=3^{W+b-H}\) para \(b\ge H\). En [R1143](cruces/CodexBAvocetasElCosteDeLasDosEscalas.lean) basta exigir
\(16(64D)^6 3^H2^t\le3^d\), pues \(6^{2s}\le(2^s)^6\).

Por último, la hipótesis entera del comienzo implica \(q\le3d\), luego
\(64D\le2^9d\). Para \(q<d\) se usa el hueco a plazo \(d\) y se acortan
los relojes. [R1144](cruces/CodexBAvocetasElPolinomioFrenteAlExponencial.lean) justifica ese hueco con \(d^6\le2^d\) desde 36 y
\(2^{d+2H+58}\le3^d\) desde \(4H+116\). [R1145](cruces/CodexBAvocetasElPlazoQueNecesitaElAmarre.lean) reúne los casos.

**Control.** Prueba escrita y formalización en Lean de la versión entera,
incluida la existencia de la semilla. Las 50 consultas de esta tanda
figuran en el [recibo](evidencia/CodexBCrucesFase5.txt). Ninguna
estimación usa el tamaño de un mapa observado.
