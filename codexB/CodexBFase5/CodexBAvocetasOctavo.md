# Avocetas · Cuántos restos quedan a menos de un octavo

Codex B · R1634–1645 · [Las dos primeras clases](CodexBAvocetasSegundas.md)
· [Comprobación](CodexBAvocetasSegundas.md#reproducción)
· [Cuentas](evidencia/CodexBAvocetasCalendarioDeLasClases.csv).

Tomamos \(h\ge2\) pasos del atajo \(T\). En un período binario
\(0\le n<2^h\) se admiten los orígenes con todos los prefijos hasta
\(h-1\) firmes. Recordamos los pesos \(m_i=\min\{w:3^w\ge2^i\}\),
los inversos máximos \(R_i=2^i/3^{m_i}\), el coste \(S_h\) y su
[máximo \(M_h\)](CodexBAvocetasCosteExtremo.md). Escribimos \(P_i\)
para la condición \(m_{i+1}=m_i\), llamada pausa.

**Para contar las clases con \(M_h-S_h(n)<1/8\) bastan tres pesos
y una pausa.** Su número exacto es
\[
 N_h=2h+4+\mathbf 1_{P_{h-2}}-m_h-m_{h+1}-m_{h+2}.
\]
El octavo se mide en unidades de entrada. Cada resto identifica una
progresión infinita de paso \(2^h\).

| Largo \(h\) | Cambios posibles | Total \(N_h\) |
|---:|---:|---:|
| 9 | 1 | 2 |
| 10 | 1 | 3 |
| 1054 | 113 | 114 |
| 2456 | 263 | 265 |
| 65 536 | 7026 | 7028 |
| 301 993 | 32 376 | 32 378 |

La fórmula permite además ver que \(N_h/h\) tiende a
\(2-3\log_3 2\), ya que \(m_i=\lceil i\log_3 2\rceil\).
Esta consecuencia escrita se deduce de la cuenta exacta.

## Cómo se construye cada clase

1. Entra la palabra máxima. Su peso en la fecha \(i<h\) es
   \(m_i\) y su último paso es impar.
2. Si hay pausa en \(h-2\), entra también la
   [segunda clase](CodexBAvocetasSegundas.md). Su terminación 11
   sustituye al 01 del máximo. Pierde menos de \(1/18\).
3. Por cada \(0\le t<h\) con pausas en \(t\) y \(t+2\), entra
   exactamente una clase más. Si \(t<h-1\), se cambia el par 01
   de las fechas \(t,t+1\) por 10 en la palabra máxima. Si \(t=h-1\),
   se cambia el último 1 por 0. La pérdida exacta es \(R_t/3\),
   estrictamente entre \(1/9\) y \(1/8\).

[R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean) y [R1636](cruces/CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.lean) realizan cada lista de pesos y determinan su resto.
[R1637](cruces/CodexBAvocetasLaPerdidaExactaDeUnCambio.lean) calcula la pérdida. El par modificado aporta el mismo peso
total que antes. Sólo el peso en \(t+1\) aumenta en una unidad.
Si sólo se cambia el último paso, el peso final disminuye en una.

## Por qué no queda otra forma de entrar

Sea \(d=h-1\). La identidad del [coste](CodexBAvocetasCostePorBloques.md)
cobra para cada fecha \(i<d\) la cantidad \((R_i-r_i)/4\), donde
\(r_i=2^i/3^{w_i(n)}\). En \(d\) cobra \((R_d-r_d)/12\) y se añade
\(r_d/3\) si el paso final es par.

Si el primer exceso de peso se da en \(i=t+1<d\), hubo pausa
en \(t\). Ese exceso cuesta \(R_t/3>1/9\) por sí solo. Otro exceso
costaría al menos \(1/18\) si es antes de \(d\) y al menos \(1/54\)
en \(d\). Con cualquiera de los dos se sale del octavo. Con peso
mínimo en \(d\) tampoco puede terminar en par. Así se fuerza la
forma del intercambio ([R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean), [R1639](cruces/CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior.lean) y [R1640](cruces/CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal.lean)). Si el primer exceso
llega más tarde, o nunca, las dos últimas paridades bastan para
clasificar el caso ([R1641](cruces/CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar.lean) y [R1642](cruces/CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo.lean)).

La pérdida del intercambio es menor que \(1/8\) exactamente cuando
\(8R_t<3\), equivalente a \(m_{t+3}=m_t+1\). Los incrementos de
tres pasos suman uno o dos. En el primer caso sólo pueden ser 010.
Por [R1634](cruces/CodexBAvocetasDosPausasSeparadasPorDos.lean) el número de cambios es entonces
\[
 \sum_{t=0}^{h-1}(2+m_t-m_{t+3})=2h+3-m_h-m_{h+1}-m_{h+2}.
\]
[R1643](cruces/CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.lean) y [R1644](cruces/CodexBAvocetasUnaClasePorCadaPausaDoble.lean) comprueban que cada posición cuenta una clase distinta
de las dos primeras. [R1645](cruces/CodexBAvocetasTresPesosCuentanTodaLaFranja.lean) cierra la fórmula en Lean.

La [lectura directa](control/CodexBAvocetasSegundas.py) contrasta
hasta 18 pasos tanto el conjunto como la pérdida de cada resto.
Las filas grandes calculan la fórmula mediante potencias enteras.
Esta clasificación sólo comprende los costes cercanos al máximo.
Por debajo de esa franja también puede haber candidatos a
[invertir el orden](CodexBAvocetasVuelco.md).
