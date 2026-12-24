# Avocetas · Dejar libre el largo de la guía

Codex B · [Una unidad en ambas paridades](CodexBAvocetasUnaUnidad.md)
· [Las distancias](CodexBAvocetasCuatroModuloSeis.md)
· [Cálculo por fases](CodexBAvocetasFasesPorDistancia.md).

Sea \(T\) el mapa abreviado y \(w_i\) el número de entradas impares
antes de la fecha \(i\). Una guía de largo \(d\) es un \(n\) con
\(w_i(n)=m_i=\lceil i\log_3 2\rceil\) para \(0\le i\le d\).

## Criterio exacto

[R1925](cruces/CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.lean) prueba que las dos afirmaciones siguientes son equivalentes para
cada \(H\), sin cota a priori sobre \(n,d\).

* Existen una guía y un menor que llegan a la misma visita en
  fechas \(d,k\) con \(k\le d,\ k\le H\).
* Existe un [caso de distancia cuatro módulo seis](CodexBAvocetasCuatroModuloSeis.md)
  con \(L+1\le H\) y \(8j\le3L\).

La segunda pregunta tiene un examen finito. Basta \(n'<2^L\) para
el origen del perfil de la segunda pregunta y una de sus \(L+1\)
inversas para la fase, por [R1915](cruces/CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.lean). El cálculo usa prefijos compartidos.
No hace falta que el perfil de largo \(L\) termine en la fase con que
se ha reconocido. Esto permite dejar libre la posición en la guía.

## Desde la reunión real

1. Por [R1918](cruces/CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.lean) se obtiene un rival ganador por pendiente, quizá más
   corto. Tomar el primero. No puede empatar el reloj por [R1895](cruces/CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.lean).
   Escribir sus fechas como \(k'=L+1,\ d=s+1+L\), con \(s>0\).
2. [R1857](cruces/CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno.lean) da \(m_s+w_{L+1}(x)=m_d+1\) y \(s+1\) activa.
   Así \(m_s=m_{s+1}\). En la guía la visita \(z=T^{s+1}n\) viene
   de dos pasos, impar y par. Tiene resto uno módulo tres. Por [R1920](cruces/CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.lean),
   \(I_i(z)R_{s+1}=R_{s+1+i}\), de modo que \(1/R_{s+1}\in[1,3/2)\)
   sirve de fase para el perfil de \(z\).
3. El rival empieza por un impar. [R1921](cruces/CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.lean) muestra que \(T x,z\)
   coinciden en la fecha \(L\) con el mismo peso. Los sufijos propios
   del rival no pueden pesar más que los de la guía. Ganarían antes
   por el segundo caso de [R1918](cruces/CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.lean). Así, tras quitar el primer paso,
   los pesos de cada prefijo del rival dominan a los del perfil.
4. [R1922](cruces/CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.lean) obtiene \(T x=z+j\), con \(j\equiv4\bmod6\) y
   \(8j\le3L\). Por tanto [R1923](cruces/CodexBAvocetasSinAcotarElLargoDeLaGuia.lean) permite excluir en todo largo los
   relojes hasta \(H\) si están descartadas las distancias hasta
   \(J\equiv4\bmod6\) con \(3(H-1)<8(J+6)\).

## Cómo vuelve un caso afirmativo

Por [R1924](cruces/CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta.lean) se encuentran con huecos acotados comienzos después de
una pausa con \(1/R_{s+1}\) en el intervalo del perfil. La pareja a
distancia \(j\) se reproduce por [R1909](cruces/CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.lean). Desde la visita a distancia
\(j\) se retrocede un paso impar, pues tiene resto dos módulo tres.
La pendiente del nuevo rival es mayor porque \(3^{m_s}<3\cdot2^s\).
En toda copia suficientemente grande [R1851](cruces/CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.lean) transfiere esa ventaja
a una reunión real. Así una sola solución de la pregunta finita
produce soluciones a largos arbitrariamente altos.

No se cubren aquí llegadas con \(k>d\). Si se busca una reunión en
un destino anterior de la misma trayectoria, los dos relojes deben
compararse con esa nueva fecha.
