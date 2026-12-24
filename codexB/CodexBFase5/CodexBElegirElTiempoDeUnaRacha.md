# Elegir el tiempo de primera llegada de una racha

Codex B · 23 de diciembre de 2026 · R603–613 · [Inicio](README.md) ·
[Las rachas de Garner](CodexBGarnerDirecto.md) · [Los prefijos](CodexBCadaPrefijo.md)

## Qué podemos elegir

**Demostrado en Lean sin suponer Collatz.** Fijar un prefijo binario
positivo p y una longitud \(L+1\). Existen constantes C y N tales que,
**para cada** \(n\ge N\) y **cada** plazo entero entre n y \(3n\),
hay \(L+1\) números consecutivos en
\[
                  [2^np,2^n(p+1))
\]
que llegan por primera vez a 1 en una misma fecha, a distancia a lo
sumo C del plazo elegido. Tienen además el mismo número de pasos
impares. Los relojes usan el atajo T que realiza \((3x+1)/2\) en los
impares. [Teorema de las primeras llegadas](cruces/CodexBLaPrimeraLlegadaTieneHorario.lean).

El prefijo dice cómo empiezan los números. n es la cantidad de bits
que se les añaden. Los viajeros dependen del plazo que se pide. Si
se eligen los plazos n y \(3n\), se obtienen rachas de una misma clase
con tiempos separados por al menos \(2n-2C\). Por tanto la igualdad
de clase permite diferencias de tiempo sin cota incluso fijando
tantas cifras iniciales como se desee.

Cada una de las dos rachas comparte también su tiempo ordinario,
pues basta sumar a la fecha del atajo el número de pasos impares.
La elección del plazo se hace para el atajo.

## Dónde aparece la reducción finita

Para un entero positivo y no divisible por tres, un bloque inverso
busca un x tampoco divisible por tres con
\[
 T^d x=y,\qquad w=w_d(x)>0,\qquad 3d\le7w,\qquad d\le35 .
\]
**R605 prueba que siempre existe.** Como x vuelve a ser una unidad,
la misma tabla se puede usar indefinidamente.

Se parte de los restos 1 y 2 módulo tres. Al conocer el resto r de
y módulo \(3^k\), se puede cerrar una hoja con una prueba
\(T^d x=r\) de peso \(w<k\) que cumpla las condiciones. La misma
prueba sirve para todo \(q\ge0\) por
\[
 T^d(x+2^d3^{k-w}q)=r+3^kq .
\]
El peso no cambia y el origen sigue siendo una unidad. Si hace falta
más precisión, las tres ramas tienen restos \(r+j3^k\) para
\(j=0,1,2\) módulo \(3^{k+1}\).

Ejemplo de una hoja. \(43\to65\to98\to49\to74\to37\to56\to28\to14\to7\).
Los 9 pasos contienen 4 impares. De una vez se cubren todos los
destinos \(7+243q\), mediante los orígenes \(43+1536q\).

**Recuento exacto.** La tabla tiene 4782 hojas con 2934 secuencias
inversas distintas y como máximo 16 tritos. Al expandirlas al mismo
módulo cubren las 28697814 unidades módulo \(3^{16}\).
[Generador y control](control/CodexBSietePasos.py) ·
[Recuento](evidencia/CodexBSietePasos.txt). El kernel de Lean
recalcula desde cada origen el destino y el peso, comprueba todas
las desigualdades y verifica que el árbol cubre los dos restos de
partida. La corrección de la búsqueda en Python es innecesaria para
el teorema.

**Límite de la reducción.** Esta tabla siempre encuentra un camino
que *llega a* un destino pedido. Para probar Collatz faltaría
controlar el camino que *sale de* cada origen. La distinción evita
convertir una afirmación de existencia en una de cobertura total.

## Cómo se elige una demora

Escribir \(\ell(x)=\lfloor\log_2 x\rfloor\). Retroceder por bloques
desde una unidad u hasta v. Sea t el tiempo total de v a u y w el
peso. R606 mantiene \(3t\le7w\) y, en todo tramo final, la misma
desigualdad con 105 de margen en el lado derecho. Sólo un bloque
queda cortado.

Definir
\[
 E=t+\ell(u)-\ell(v).
\]
El primer término de
\(3^w v\le 2^t u\) da \(\ell(v)+w\le t+\ell(u)\).
Por tanto E aumenta al menos en uno al añadir un bloque. Como
\(T(x)\le2x\), un bloque de hasta 35 pasos aumenta E a lo sumo en
70. Para cualquier h se puede parar con \(h\le E<h+70\).

Por \(2^{19}\le3^{12}\) se obtiene
\[
 19w+12\ell(v)<12t+12(\ell(u)+1),\qquad
 19\ell(v)\le9E+19\ell(u)+27 .
\]
Cuando \(h\le2n\), la segunda cota deja disponible cualquier margen
fijo de cifras entre \(\ell(v)\) y n si n es suficientemente grande.
La diferencia entre 19 y 18 es importante.

## Cómo se coloca una fila en el prefijo

R611 es útil por separado. Fijar p y L. Existe B tal que para
**todo** v no divisible por tres y todo \(n\ge\ell(v)+B\), hay
\(L+1\) números consecutivos bajo el prefijo p que pasan por v a la
misma fecha d, con un mismo peso a, y cumplen
\[
                  a\le B,\qquad |d+\ell(v)-n|\le B .
\]
El mismo B sirve aunque v vaya cambiando con n.

1. R609 escribe \(v=2^zq+r\) con \(0\le r<2^z\), una de finitas
   cabeceras positivas q y \(\ell(v)-z\) acotada. Si el resto no es
   cero, \(q\ge4p+2\).
2. Para cada cabecera, [R507](cruces/CodexBCualquierCocienteEntero.lean)
   elige k y a con \(4p+1<2^k q/3^a<4p+2\). Se puede pedir a tan
   grande como se requiera para el paso siguiente. La holgura cubre
   el resto r. El cociente \(m=\lfloor2^k v/3^a\rfloor\) pertenece
   a \([2^{z+2}p,2^{z+2}(p+1))\).
3. Tomar \(s=n-z-2\). El resto \(y=2^k v\bmod3^a\) es una unidad.
   [R508](cruces/CodexBUnaFranjaParaTodosLosPrefijos.lean) da una
   racha de \(L+1\) sufijos i menores que \(2^s\) con
   \(T^s(2^s m+i)=3^a m+y=2^k v\), todos de peso a.
4. Otros k pasos pares llevan a v. Hay finitas cabeceras y por eso
   se puede usar un mismo umbral y un mismo B para todas.

## Cómo se juntan los dos resultados

Pedir una demora h entre 0 y \(2n\). La racha llega a v y de allí
sigue hasta u. La fecha es \(d+t=n+h+O(1)\), pues
\(t-\ell(v)=E-\ell(u)\). R612 vale para cualquier unidad u. Si se
quiere la primera llegada a 1 se usa \(u=5\). Después del 5 vienen
8, 4, 2 y 1. Una aparición anterior del 1 imposibilitaría la visita
al 5. El ajuste final añade cuatro pasos y un impar.

## Archivos de prueba

- [R603, una hoja y su progresión](cruces/CodexBLaPruebaDeUnBloqueInverso.lean).
- [R604, partición en tres](cruces/CodexBLasTresRamasDelCertificado.lean).
- [R605, tabla completa](cruces/CodexBSietePasosPorCadaTresImpares.lean).
- [R606, control de todos los tramos finales](cruces/CodexBElRestoDeUnaRutaInversa.lean).
- [R607, crecimiento de la demora](cruces/CodexBLaDemoraSobreElLogaritmo.lean).
- [R608, elegir la demora](cruces/CodexBEligeLaDemoraDeUnaRuta.lean).
- [R609, cabeceras finitas](cruces/CodexBUnPrefijoCortoParaRegularLaEscala.lean).
- [R610, paso del cociente a la fila](cruces/CodexBDelCocienteAUnaFilaDeViajeros.lean).
- [R611, peso inicial uniforme](cruces/CodexBUnNumeroFijoDeImparesParaTodoDestino.lean).
- [R612, plazos para cualquier unidad](cruces/CodexBElRelojDesdeUnoHastaTres.lean).
- [R613, primera llegada a 1](cruces/CodexBLaPrimeraLlegadaTieneHorario.lean).
