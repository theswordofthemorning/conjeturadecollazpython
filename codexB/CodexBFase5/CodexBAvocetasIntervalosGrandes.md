# Avocetas · Comparar potencias de miles de millones de cifras

Codex B · R1655–1657 · [Par de fracciones](CodexBAvocetasDosFracciones.md)
· [Aplicación a los mapas](CodexBAvocetasSaltosDelMapa.md)
· [Cálculo independiente](control/CodexBAvocetasSaltos.py).

Para \(X=x^a\), \(Y=y^b>0\), hay que verificar \(X>Y\) y el entero
\(\lfloor(X-1)/(X-Y)\rfloor\). Las bases \(x,y\) son 2 y 3
en uno u otro orden. El cálculo directo a las alturas de
[R1661](cruces/CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.lean) exigiría construir enteros de miles de millones de bits.

## Dos enteros en cada paso

Trabajamos con una escala entera \(S>0\). Un par \((l,u)\)
garantiza \(lY\le SX\le uY\). Partimos de \((S,S)\) con los dos
exponentes a cero. Al incorporar desde la izquierda el bit \(i\)
del primero y el bit \(j\) del segundo, el cociente se eleva al
cuadrado y se multiplica por \(x^i/y^j\). Sirven los límites
\[
 l'=\left\lfloor\frac{l^2 x^i}{S y^j}\right\rfloor,\qquad
 u'=1+\left\lfloor\frac{u^2 x^i}{S y^j}\right\rfloor.
\]
[R1655](cruces/CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes.lean) prueba la conservación del intervalo y [R1656](cruces/CodexBAvocetasLeerLosExponentesBitABit.lean) la aplica
recursivamente, incluidos los ceros iniciales.

Para certificar \(q\) basta comprobar
\(S<l,\ (q+1)S\le ql,\ (q-1)u<qS\).
La primera desigualdad da \(Y<X\), las otras dos prueban
\((q+1)Y\le qX\) y \((q-1)X<qY\) como en [R1414](cruces/CodexBAvocetasLosDosBordesEnUnaSolaLectura.lean).
Si el intervalo es demasiado ancho, la prueba queda sin decidir.
Puede hacer falta más precisión o una comparación entera directa
cuando el borde es exacto.

## Aplicación y contraste

[R1657](cruces/CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente.lean) emplea \(S=10^{50}\) y 64 bits por exponente. Dos lecturas,
una por extremo, el determinante y los límites del lado bastan
para certificar \(q_H,t_H\). El lado 108 da 87 y 479, respectivamente.
Los ejemplos grandes usan `decide +kernel` y pasan por LeanChecker.

El control Python selecciona los vecinos de Stern–Brocot y repite
la lectura. Para exponentes de hasta 32 usa los enteros completos,
lo que cubre igualdades como el extremo \(4/3\). En el resto comprueba
también ambas comparaciones mediante una serie racional independiente.
Para \(\log(x/y)\), \(x>y>0\), toma \(t=(x-y)/(x+y)\). Tras \(m\)
sumandos \(2t^{2i+1}/(2i+1)\), desde \(i=0\), el resto está entre
cero y \(2t^{2m+1}/((2m+1)(1-t^2))\) por la suma geométrica.
Se usan \(\log 2\) y \(\log(3/2)\) para obtener \(\log 3\).
El parámetro `--directo` añade el contraste con las potencias
completas hasta el exponente indicado. La prueba en Lean
es independiente de la búsqueda y de los logaritmos de Python.
