# Cuánto mapa necesita la prueba de una V

Codex B · Fase 5 · R424–430 · 23 de diciembre de 2026

**Demostrado en Lean**. La [prueba por diferencia de mapas](CodexBLaFraccionDeDosViajeros.md)
compara \(T^m x\) y \(T^d y\) con \(m\ge d\). Si lee \(N=m+k\)
letras, su criterio de radio reconoce exactamente la congruencia de
ambos destinos módulo \(2^k\). Para \(x,y>0\) esa congruencia da
igualdad de enteros bajo la condición

\[
 \boxed{3^m(\max(x,y)+1)<2^m(2^k+2).}
\]

La desigualdad estricta importa. En la igualdad existen ejemplos
en los que el criterio acepta incluso la señal de primera V y una
cifra más la descarta.

## Por qué hay dos unidades

Para cada \(j\le m\) el laboratorio ya daba
\(2^m(T^j x+1)\le3^m(x+1)\) en el [precio inverso](cruces/CodexBPrecioInverso.lean).
Bajo la condición del recuadro, ambos destinos están entre 1 y
\(2^k\). Cada residuo aparece exactamente una vez en ese intervalo.
En la igualdad puede aparecer también \(2^k+1\), indistinguible
de 1 al leer sólo los \(k\) bits bajos.

## Quién alcanza la igualdad

Contra el destino 1, si se cumple
\(3^m(x+1)=2^m(2^k+2)\), la falsa coincidencia ocurre exactamente
cuando \(2^m\mid x+1\). Los \(m\) pasos fueron todos impares.
Escribiendo \(x+1=2^m s\), basta que \(3^m s=2^k+2\).
Entonces \(T^m x=2^k+1\). Son exactamente \(k\) bits en común.

La segunda semilla \(y\) puede ser cualquiera menor que \(x\)
con \(T^m y=1\). Para \(m>0\), su paso anterior vino del 2,
mientras el de \(x\) fue impar. Por eso el criterio de primera V
también se satisface. Un ejemplo pequeño es \(x=7,\ y=1,\ m=2,\ k=4\).
Los destinos son 17 y 1. Con seis letras el criterio finito los
confunde, con siete los separa.

## Desde cualquier padre y cualquier subfamilia

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=c+2^b3^h n\). Fijamos \(D=16+b\) y \(a=P_r(c)\). El valor
después de la cabecera recorre exactamente

\[
         T^D a+3^{S_D(a)+h+2} n.
\]

Se reutiliza [la colocación ternaria](cruces/CodexBAlcanzaCadaViajero.lean)
para que el valor \(X=T^D x\) de esa progresión cumpla las dos
ecuaciones del borde. Se puede elegir un \(y\) que llegue a 1
en cualquier otra subfamilia prefijada, incluso en la misma.
Para ese \(y\) hay fechas \(m\) arbitrariamente grandes con
\(T^m(T^D y)=1\). **Después de elegir cada fecha** se puede pedir
una precisión \(k\) arbitrariamente grande y encontrar \(x>y\)
que dé la falsa primera V.

La igualdad del recuadro se alcanza para los valores después
de la cabecera \(X=T^D x,\ Y=T^D y\). Desde las semillas originales
la falsa V aparece a fecha \(D+m\) con lectura \(D+m+k\), y se
deshace en la lectura siguiente. No se afirma la igualdad del
recuadro desde la raíz para todos los padres. Tampoco se afirma
un coste mínimo de cualquier algoritmo que conozca \(x,y\).
El límite corresponde a esta prueba por congruencia y altura.

## Evidencia

**Recuento exacto** de ocho ejemplos pequeños de igualdad en
[el control](evidencia/CodexBFraccionDelMapa.txt).
**Demostrado en Lean** para las progresiones infinitas en
[R424](cruces/CodexBElUmbralParaDosEnterosPositivos.lean),
[R425](cruces/CodexBLaIgualdadEnElBorde.lean),
[R426](cruces/CodexBElBordeEnTodasLasRachas.lean),
[R427](cruces/CodexBLaUltimaLecturaQueEngana.lean),
[R428](cruces/CodexBElBordeDeCualquierSubfamilia.lean),
[R429](cruces/CodexBLaAlarmaEnElMapaOriginal.lean) y
[R430](cruces/CodexBElUmbralSeAlcanzaEnTodasPartes.lean).
