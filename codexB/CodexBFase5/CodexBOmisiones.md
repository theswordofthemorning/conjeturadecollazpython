# R77 · Cuándo se puede dejar un punto sin relevo

Codex B · 22-12-2026 · [Los puntos críticos](CodexBCortesCriticos.md) · [Coste óptimo](CodexBReservaMinima.md)

Raíz → los 6800 padres → cualquier elección de viajeros, con o sin
regla aritmética. Todos pueden usar las fechas 0 a 44. Sólo los
viajeros con permiso pueden usar la 45. Un punto crítico queda
**bloqueado** si ningún viajero con permiso llega a él en 44.

## La excepción exacta

**Demostrado en Lean.** La red representa exactamente la igualdad
identitaria si y sólo si se cumplen ambas condiciones.

1. Cada punto bloqueado está en un ciclo.
2. En cada clase de igualdad identitaria hay a lo sumo un punto
   bloqueado.

La primera condición exige que el propio punto vuelva a sí mismo.
No basta con que en el futuro alcance un ciclo. Los puntos críticos
son mayores que 2. Una omisión así en una red exacta daría un ciclo
distinto del conocido. No se ha encontrado ninguna.

**Por qué.** Primero se demuestra que los encuentros de la red se
leen siguiendo cada órbita hasta su primer punto bloqueado inclusive,
o indefinidamente si no lo hay. En efecto, para seguir después de una
cita en un punto no bloqueado se cambia al viajero que lo ve antes de
44 o al que lo ve en 44 con permiso. Cada cambio es un enlace. En
sentido inverso, ningún viajero con una fecha autorizada puede haber
pasado ya por un punto bloqueado. La propiedad se conserva al componer
enlaces. [Lectura por primer corte](cruces/CodexBPermiso45.lean),
`por_corte`.

Si z queda bloqueado hay un viajero que llega a z en 44. Otro llega
a \(Tz\) a más tardar en 44. Sus órbitas se juntan. La exactitud
exige que el segundo también llegue a z. Como no lo puede hacer antes
de 44, desde \(Tz\) hay un camino de vuelta a z. El primer corte es
único, lo que impide dos bloqueos distintos en la misma clase.

Recíprocamente, si una clase contiene un punto bloqueado z que vuelve
a sí mismo, todos los miembros de la clase terminan pasando por z.
Si además es el único bloqueo, todos pueden juntarse allí. Una clase
sin bloqueo permite seguir libremente hasta cualquier reunión.
[Prueba en ambas direcciones](cruces/CodexBCortesYOmisiones.lean),
`caracterizacion`.

## Lo que cambia si se decide mirando cifras

**Demostrado en Lean.** Supóngase que cada rechazo se puede justificar
con una congruencia. Para cada viajero rechazado w existe algún
\(m_w>0\) tal que todos los viajeros congruentes con w módulo \(m_w\)
también son rechazados. Se admite un módulo distinto para cada w,
sin cota común. La red es exacta **si y sólo si cubre todos los puntos
críticos**.

Esto incluye las reglas periódicas por padre y las que deciden cada
rechazo leyendo una cantidad finita y variable de cifras finales.
No se exige que una respuesta afirmativa tenga certificado finito.

La prueba combina dos hechos.

- Las preimágenes posibles de z a profundidad 44 son finitas porque
  \(w\le 2^{44}z\). Si se rechazan todas por congruencias, se toma
  un múltiplo común m de esos módulos. Todo y congruente con z módulo
  \(3^{44}\cdot589824\,m\) queda igualmente bloqueado. La
  [inversión de una progresión](cruces/CodexBRetrocesoDeUnaClase.lean)
  transporta una hipotética llegada autorizada de y hasta z, y
  mantiene la pertenencia a W.
- Cualquier progresión que contiene un positivo z también contiene
  compañeros de z arbitrariamente grandes. Para un módulo \(2^b q\),
  q impar, sean \(v=T^b z\) y \(p=\text{peso}_b(z)\). Se elige
  \(1+3^{p+1}qk=2^d\) con k grande, usando Euler. Entonces
  \(y=z+2^b q(3vk)\) cumple \(T^b y=2^d v\) y \(T^{b+d}y=v\).
  [Construcción directa](cruces/CodexBCopiasEnProgresion.lean), `copia`.

Un solo bloqueo con esos certificados daría dos puntos bloqueados en
la misma clase. Eso contradice la condición 2 aunque se admitan ciclos
desconocidos. [Teoremas](cruces/CodexBPermisosLocales.lean), `cilindro`,
`borde`, `criterio` y `periodica`.

## Alcance para otras listas de fechas

Si se permiten huecos entre 0 y 44, completar esas fechas sólo agrega
encuentros verdaderos. Por tanto la condición de cubrir cada
punto crítico sigue siendo **necesaria** bajo la hipótesis de rechazo
por congruencias. Para la suficiencia en una red con huecos también
hay que justificar los demás enlaces. Véase
[`amplia`](cruces/CodexBReservaMinima.lean).

La distinción conecta con [el muro de la ventana de 17](CodexBSinTabla17.md).
Allí se decide el mínimo de una componente. Aquí se decide qué
enlaces conservar para que las componentes representen toda la
igualdad. Son preguntas distintas.
