# Avocetas · ¿Se repite esta lista en toda una progresión?

Codex B · R1562–1574 · [Listas de tamaño sin cota](CodexBAvocetasListasSinCota.md)
· [Los ocho casos del censo](CodexBAvocetasOchoListas.md).

Tomamos una lista finita \(I\) de pares de naturales, sin contar
repeticiones. Se pregunta si hay \(A>0,\ B>1\) tales que **para
todo** \(q\ge0\), las [esquinas de dos plazos](CodexBAvocetasDosPlazos.md)
de \(Aq+B\) sean exactamente \(I\). Se incluye la posibilidad
\(I=\varnothing\). Todos los pasos son del atajo \(T\). Un par
\((d,k)\) significa que \(T^d n=T^k x\) con \(x<n\). Ambos
relojes admiten cero.

## La decisión finita

Sea \(H\) el máximo entre 1 y todas las coordenadas en \(I\).
Escribamos \(P=6^H\). Una base \(n>0\) **pasa la prueba** si cumple
estas tres condiciones.

1. Hay un par \((D,0)\) en \(I\).
2. Hay un par \((0,k)\) en \(I\), o bien \(3\mid n\) y hay un
   par \((1,k)\) en \(I\).
3. Las esquinas calculadas en \([0,H]\times[0,H]\) son
   exactamente \(I\). Buscar una esquina en ese cuadro sólo
   requiere mirar dentro del mismo cuadro.

**En alguna progresión.** Es necesario y suficiente que pase la
prueba algún \(n\) entre \(P\) y \(2P-1\), ambos incluidos. Sirve
la progresión \(n+Pq\) ([R1569](cruces/CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion.lean)).

**Desde un origen dado \(n>1\).** Es necesario y suficiente que
pasen la prueba tanto \(n\) como \(n+P\). También aquí sirve el
paso \(P\). Si \(n\ge P\) basta probar \(n\) ([R1568](cruces/CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista.lean) y [R1570](cruces/CodexBAvocetasLaPruebaFinitaDeCualquierOrigen.lean)).
Una progresión que contenga a \(n\) siempre se puede empezar de
nuevo en ese término.

[R1571](cruces/CodexBAvocetasUnaVersionAcotadaDeLosExtremos.lean) construye el lado y revisa los extremos en la propia lista.
[R1572](cruces/CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion.lean) da las funciones booleanas `alguna I` y `desde n I` y
demuestra su corrección. Se demuestra decidibilidad aunque el
costo de enumerar el bloque entero pueda ser prohibitivo. No se
afirma que \(P\) sea el menor paso.

Se probaron las siguientes decisiones importando el módulo de R1572.
Las cuatro primeras se comprobaron por reducción con `decide`.
Las dos finales se ejecutaron con `#eval` y ambas devolvieron `true`.

```lean
import CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion
open CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion
example : alguna ∅=false := by decide
example : alguna {(1,0)}=true := by decide
example : desde 6 {(1,0)}=true := by decide
example : desde 3 {(1,0)}=false := by decide
#eval desde 5 {(0,1),(2,0)}
#eval alguna {(0,1),(2,0)}
```

## Por qué son necesarios los dos extremos

**Descenso.** Sea \(n=Aq+B\) con \(A=2^r U>0\), \(U\) impar y
\(B>0\). Por paridades,
\[
 T^r(Aq+B)=T^r B+3^{w_r(B)}Uq.
\]
El coeficiente de \(q\) es impar. Se puede imponer que la imagen
sea múltiplo de \(2^{r+1}\) en toda una subprogresión. En ella
\(T^{2r+1} n<n\) porque
\(2^r(T^r n+1)\le3^r(n+1)\) y \(2\cdot3^r\le2^{2r+1}\).
El primer descenso da una esquina con reloj del socio cero
([R1562](cruces/CodexBAvocetasLaParteImparYUnaDivisionElegida.lean) y [R1563](cruces/CodexBAvocetasUnaBajadaDentroDeCualquierProgresion.lean)).

**Comienzo.** Si \(3\nmid B\), escribimos \(A=3^r U\) con
\(3\nmid U\). Se elige \(s\) con \(3^r\mid 2^s B+1\) por el
ajuste de potencias de dos módulo potencias de tres. Entonces
\[
  2^s n+1=3^r\big((2^s B+1)/3^r+2^s Uq\big).
\]
El último coeficiente es una unidad módulo tres. Se puede imponer
que el paréntesis sea múltiplo de \(3^h\) con \(h=2(s+2)\).
Escribiendo \(2^s n+1=3^h z\), el socio \(2^h z-1<n\) hace
\(h\) pasos impares y \(s\) divisiones hasta \(n\). Da una esquina
con reloj del origen cero ([R1564](cruces/CodexBAvocetasAjustarElOrigenLibreDeTres.lean) y [R1565](cruces/CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir.lean)).

Si una lista fija cubre toda una progresión, contiene por tanto
los extremos obtenidos en cualquiera de sus subprogresiones.
Siempre incluye un par con \(d\le1\) por [R1556](cruces/CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso.lean). Si no tiene
ninguno con \(d=0\), todos los orígenes son múltiplos de tres.
Un solo término que no lo fuera permitiría empezar allí una cola
y aplicar el argumento anterior ([R1566](cruces/CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.lean)).

## Por qué bastan

El par \((D,0)\) impide una esquina posterior a \(D\). El par
inicial impide una esquina con reloj del socio superior a \(k\).
Cuando la fecha propia inicial vale 1 se usa que ningún menor
alcanza un múltiplo de tres antes de que éste salga. Así el cuadro
determina toda la lista ([R1567](cruces/CodexBAvocetasReconocerUnaListaEntreDosExtremos.lean)).

Desde \(P\), la condición sobre el cuadro tiene período \(P\) por
[R1558](cruces/CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas.lean). El resto módulo tres se conserva porque \(H\ge1\). Una
fila infinita de paso cualquiera alcanza el tramo periódico y
su prueba se reduce a un representante en el segundo bloque. Si se
exige empezar en \(n\), el término \(n+AP\) de esa fila tiene la
misma prueba que \(n+P\). Recíprocamente, si ambas bases pasan,
la primera da \(q=0\) y la segunda garantiza todos los \(q\ge1\).

## Dentro de cada familia hay una fila constante

[R1573](cruces/CodexBAvocetasUnCuadroComunEnCualquierFamilia.lean) y [R1574](cruces/CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion.lean) prueban que toda progresión de paso positivo contiene
una subprogresión de términos mayores que uno con la misma lista
completa. Primero se fija un descenso común. En esa subprogresión
se fuerza el encuentro en 0 si la nueva base es libre de tres.
Si es múltiplo de tres, se triplica el paso para conservar el
resto y se fuerza el encuentro en 1. Las dos cotas dan un cuadro
común. Basta entonces escoger una subprogresión alta del mismo
resto módulo \(6^H\).

La lista vacía falla ya en la primera condición. Esto excluye que
ocupe una progresión completa, y deja abierta su posible aparición
en un solo número mayor que uno.
