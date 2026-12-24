# Avocetas · Reuniones efectivas en la guía directa

Codex B · [Distancia seis](CodexBAvocetasDistanciaSeis.md)
· [Criterio del adelanto](CodexBAvocetasRelojDelRival.md).

En el mapa abreviado \(T\), defínanse \(m_i=\lceil i\log_3 2\rceil\)
y \(R_i=2^i/3^{m_i}\). Un natural \(n\) sigue la guía hasta \(d\)
si antes de cada fecha \(0\le i\le d\) ha usado \(m_i\) pasos impares.
Las visitas parten de \(T^0n=n\). Hay un **turno** en \(i\) si

\[
 \frac{177147}{262144}<R_i\le\frac{729}{1024}.
\]

* [R1968](cruces/CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.lean) da el primer turno en \(i=9\) y los saltos 19 o 27 entre
  turnos sucesivos. Los primeros índices son 9, 28, 47, 74 y 93.
  Todo bloque de 27 fechas contiene un turno, y 27 es el mínimo.
* [R1969](cruces/CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.lean) toma \(i+L\le d,\ R_i>2/3\) y \(z=T^i n\). El perfil de
  \(z\) tiene fase \(1/R_i\). La reunión con \(z+6\) a peso igual
  y con pesos parciales ordenados ocurre en \(L\) exactamente
  cuando hay turno y \(L\ge33\). En cada turno con 33 pasos
  disponibles, la primera igualdad de visitas a igual reloj es
  \(T^{33}z=T^{33}(z+6)\), incluso sin pedir igualdad de pesos
  al buscar una visita anterior.
* [R1970](cruces/CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia.lean) da una reunión real para toda guía hasta 42 tomando \(i=9\).
  Si la guía llega hasta \(m+59\), hay una en algún índice
  \(m\le i<m+27\). En efecto \(i\le m+26\) y quedan 33 pasos.
  El resto de \(z\) es uno módulo tres, así que no hay entrada
  impar a \(z+6\).

El plazo 27 se refiere al turno definido por la fase. Una reunión
con otros pesos o a otra distancia sería otra pregunta. Tampoco se
supone una trayectoria natural que siga la guía infinitamente.
