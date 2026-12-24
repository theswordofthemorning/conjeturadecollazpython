# Avocetas · Período mínimo del conjunto de respuestas

Codex B · [Las horas permitidas](CodexBAvocetasHorasActivas.md)
· [Una base con 1 512 cambios](CodexBAvocetasDestinoSinRival.md).

Para \(D,K\) fijos, registrar para cada \(0\le d\le D,\ 0\le k\le K\)
si algún \(x<n\) alcanza, en a lo sumo \(k\) pasos del atajo, alguno
de los destinos \(n,Tn,\ldots,T^d n\). Por [R1597](cruces/CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.lean) este conjunto de
respuestas equivale a la lista de esquinas de la ventana.
Un período común eventual conserva **cada respuesta** al sumar el
período a \(n\), desde algún origen en adelante.

**Si \(D\ne3\), \(K\ge1\) y se dispone de una base de [R1863](cruces/CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.lean)
hasta \(K\)**, [R1873](cruces/CodexBAvocetasElPeriodoMinimoDeLosDosRelojes.lean) prueba que el período mínimo común eventual es

\[
  2^D\,3^{m_{a(K)}}.
\]

Aquí \(m_i\) es el primer peso con \(3^{m_i}\ge2^i\) y \(a(K)\)
es la última posición activa hasta \(K\). La [base de 4 096](CodexBAvocetasDestinoSinRival.md)
se verificó con Python. La implicación formal vale para cualquier
horizonte que pase ese control. Por ejemplo, para \(D=K=36\)
hacen falta 36 bits y 23 tritos. Aumentar sólo \(D\) no cambia el
número de tritos.

## Qué obliga a pagar cada factor

[R1867](cruces/CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.lean) prueba la suficiencia desde el borde de [R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean) y la necesidad
de todos los tritos por la pregunta de fecha propia cero.
Para exigir los bits se usa que cualquier período eventual de las
reuniones reales también conserva la comparación por pendientes desde
algún umbral. Una respuesta periódica desde cero conserva ahí mismo
todos sus períodos eventuales.

1. Si \(m_D=m_{D-1}+1\), [R1868](cruces/CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso.lean) usa dos orígenes que sólo difieren
   en la última paridad de la guía. El que acaba en par desciende
   por pendiente y el que termina en impar sigue arriba. Ya en
   \(K=0\) el período necesita \(2^D\).
2. Si \(m_D=m_{D-1}\) y \(D\ge6\), se usa \(K=1\).
   [R1869](cruces/CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.lean) permite restringir los orígenes a múltiplos de tres para
   eliminar al rival en la fecha propia cero. En el índice de esos
   múltiplos, \(2^D\) ya es un período de la comparación.
   Sean \(D=r+3,\ b=m_D-1\). Por [R1871](cruces/CodexBAvocetasDosTerminacionesParaExigirElUltimoBit.lean) y [R1872](cruces/CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.lean) se pueden prescribir
   \(b\) impares consecutivos seguidos de \(r-b\) pares y acabar
   alternativamente en `100` o `101`. Los primeros \(D-1\) bits
   coinciden. Con `100` se llega a un entero dos módulo tres con
   pendiente inferior a \(3/2\), que admite al rival de un paso.
   Con `101` todas las pendientes desde la segunda fecha son
   superiores a \(3/2\). [R1870](cruces/CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor.lean) excluye al rival.
3. Para \(D=0\) no hay factor binario. Los largos 1, 2, 4 y 5
   pertenecen al primer caso. El primer largo en pausa, \(D=3\),
   exige un análisis separado.

Que la **lista entera** tenga este período mínimo no significa que
cada una de sus preguntas por separado lo necesite. Tampoco fuerza
que la lista contenga una reunión.
