# Avocetas · Una respuesta común en la rama inversa

Codex B · [La base numérica](CodexBAvocetasDestinoSinRival.md)
· [El período mínimo](CodexBAvocetasTercerBit.md)
· [La guía de los pesos](CodexBAvocetasCosteExtremo.md).

Para el atajo \(T\) sobre naturales, \(w_i(x)\) cuenta entradas
impares entre las fechas 0 e \(i-1\), y
\(\lambda_i(x)=3^{w_i(x)}/2^i\). Escribimos
\(m_i=\lceil i\log_3 2\rceil\), \(f_i=\lfloor i\log_3 2\rfloor\)
y \(R_i=2^i/3^{m_i}\). En cero ambos pesos son cero.
Para \(i>0\), \(f_i=m_i-1\).

## Una pregunta por horizonte

Un extremo de largo \(L\) es el destino de una trayectoria de \(L\)
pasos cuyos últimos \(i\) pasos contienen \(f_i\) impares para cada
\(0\le i\le L\). En sentido directo los pesos son \(f_L-f_{L-i}\).
[R1882](cruces/CodexBAvocetasLaGuiaLeidaHaciaAtras.lean) prueba que existen extremos a cualquier largo. [R1883](cruces/CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.lean) comprueba
que sus sufijos realizan los largos menores.

Fijar \(H\) y tomar **un solo extremo** de largo \(H+1\). Preguntar
si existe una llegada desde algún \(x\) a ese entero en \(k\le H\)
pasos con pendiente estrictamente superior a uno. A fecha propia cero
es la comparación de [R1862](cruces/CodexBAvocetasElPrimerRivalDelPropioDestino.lean). Todos los extremos comparten el mismo
resto módulo \(3^{f_{H+1}}\), suficiente para las respuestas hasta
\(H\) por [R1884](cruces/CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.lean). Por tanto la elección del extremo es indiferente.

* Si la respuesta es negativa, [R1885](cruces/CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.lean) proporciona la premisa de
  [R1881](cruces/CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.lean) hasta \(H\). Queda fijado el período mínimo eventual común
  para todo plazo propio y todo plazo rival hasta \(H\).
* Si es afirmativa, la respuesta persiste en todos los horizontes
  mayores. Llamamos **atajo de la rama inversa** a esta llegada.
  La consecuencia para las reuniones se detalla abajo.

El signo de la pregunta cambia a lo sumo una vez. El destino de la
[prueba de 4 096](CodexBAvocetasDestinoSinRival.md) admite un paso
inverso par adicional, pues \(f_{4097}=f_{4096}=2584\).
No se encontró un atajo hasta ese horizonte.

## Si aparece un atajo, qué se puede forzar

Para cada \(k\ge1\), se obtienen dos constantes \(D,M\) con la
siguiente propiedad. Si \(n>1,\ d\ge M\) y la trayectoria por
\(d+2\) pasos tiene pendientes al menos uno para las fechas
\(0\le i<d+2\) y pérdida a lo sumo \(k/9\), algún menor llega
a un destino de la trayectoria en plazos \(D,H\).
La pérdida se mide en unidades del origen como en
[el máximo del coste](CodexBAvocetasCosteExtremo.md).
[R1890](cruces/CodexBAvocetasUnPlazoUniformeSiFallaElCertificado.lean) prueba esta implicación sin la cota de Rhin.

1. Poner \(L=H+1\). Se busca una fecha \(e\ge L\) cuya fase sea
   mayor que todas las \(R_i\) con \(1\le i\le L\). Si los pesos
   propios son los mínimos entre \(e-L\) y \(e\), [R1886](cruces/CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa.lean) da
   \(m_e-m_{e-i}=f_i\). Así \(T^e n\) es un extremo.
2. Una llegada en \(j\le H\) por el atajo tiene \(j>0\) y
   pendiente al menos \(3^{m_j}/2^j\), estrictamente mayor que
   \(3^{m_e}/2^e\). Por [R1887](cruces/CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro.lean) el rival es menor que \(n\) en cuanto
   éste supera el borde del plazo propio.
3. Por [R1888](cruces/CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada.lean) hay un largo \(B>L\) que garantiza una fecha así en
   cada bloque de \(B\) posiciones, dejando los \(L\) pasos de
   margen dentro de ese bloque. Basta [cubrir el intervalo](CodexBAvocetasTechoDelRetorno.md)
   entre \(\max_{1\le i\le L} R_i\) excluido y 1 incluido.
   Por [R1627](cruces/CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.lean) hay a lo sumo \(2k\) posiciones de peso excesivo
   antes de la fecha \(d+1\). [R1889](cruces/CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas.lean) encuentra una ventana intacta
   entre los primeros \(2k+1\) bloques.
4. Poner \(D=(2k+1)B,\ A=\max(8k+2,\mathrm{borde}(D))\)
   y \(M=\max(D,k(2A+6))\). Para \(d\ge M\), [R1749](cruces/CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.lean) garantiza
   \(n>2^A\), suficiente para la comparación real.

La implicación es condicional. Falta saber si existe el primer atajo
y sigue abierto el caso de pérdidas sin límite fijo.
