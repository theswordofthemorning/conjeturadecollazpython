# Avocetas · La familia entera vuelve a la vez

Codex B · R1760–1764 · [Plazo óptimo](CodexBAvocetasCopiasGuia.md)
· [Los seis cierres](CodexBAvocetasSeisCierres.md).

Se toma el atajo, todas las paridades de largo \(h=d+1\), \(d>0\),
y los pesos mínimos \(m_j=\min\{w:3^w\ge2^j\}\). Se consideran todos
los restos \(y\bmod 2^h\) que cumplen \(w_j(y)\ge m_j\) hasta
\(j=d\), con el último bit libre. La pérdida es el máximo \(M_h\)
del sumando menos el sumando del propio resto, en unidades del origen.

**Existe un mismo calendario para copiar todos esos restos, con
todos sus excesos de peso, el orden de las pérdidas y los empates.**
Se usa el calendario de las copias de los \(d\) primeros dígitos de
la guía. Para cada inicio \(i\) del calendario se antepone a cada
palabra la guía de largo \(i\). Si \(J_i(y)\) es el resto resultante
módulo \(2^{i+h}\), se tiene
\[
 \begin{aligned}
 w_{i+j}(J_i(y))-m_{i+j}&=w_j(y)-m_j\quad(0\le j\le d),\\
 M_{i+h}-S_{i+h}(J_i(y))&=R_i(M_h-S_h(y)),\quad R_i=2^i/3^{m_i}.
 \end{aligned}
\]
Cuando \(i>0\), \(1/3<R_i<1\). Una pérdida positiva se reduce
estrictamente. Puede entrar en el presupuesto una clase que antes
quedara fuera.

## Qué se conserva

* [R1760](cruces/CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.lean) aplica la unión de dos palabras de [R1297](cruces/CodexBAvocetasUnirDosPalabrasDeParidades.lean). El prefijo
  corresponde a un solo resto \(x\bmod 2^i\). Para recuperar \(y\)
  se lee \(T^i J_i(y)\bmod 2^h\). Esto da una biyección con la
  parte de los restos largos que tiene ese prefijo.
* [R1761](cruces/CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.lean) usa \(m_{i+j}\le m_i+m_j\). Cualquier anteposición de la
  guía conserva la firmeza. Si hay igualdad para todos \(j\le d\),
  también se recupera la firmeza al quitarla. La palabra máxima
  sigue siendo máxima exactamente en esos inicios.
* [R1762](cruces/CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.lean) aplica la identidad de [R1612](cruces/CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.lean) a los dos tramos. Aun sin
  igualdad de pesos mínimos, \(S_{i+h}(J_i(y))=S_i(x)+R_i S_h(y)\).
  Con la palabra máxima de referencia, [R1763](cruces/CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia.lean) obtiene la fórmula
  de pérdida.
* [R1764](cruces/CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos.lean) prueba que el menor largo de ventana que garantiza una
  copia con todas las propiedades anteriores es el mismo \(a\)
  de [R1733](cruces/CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.lean). Por ejemplo, con \(h=45\), cada tramo de 46 posiciones
  ofrece un inicio. Los saltos posibles son 19 y 46.

## Cuál es el límite

Aunque \(y\) sea pequeño, si \(i\ge2\) y \(2L+1\le i\), cualquier
representante \(z\) con ese prefijo satisface
\[
 2^L<3z+2L+3 .
\]
En efecto \(z>1\) por las dos primeras paridades, y [R1746](cruces/CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.lean) excluye
que las primeras \(2L+2\) posiciones sean mínimas con un origen
menor o igual que el umbral. Esto explica que puedan coexistir
un calendario infinito de copias y [últimos largos para orígenes
acotados](CodexBAvocetasTechoDeLaFranja.md). Se conserva una clase
de paridades. Para aplicar el resultado a la conjetura falta
controlar encuentros de valores enteros concretos.
