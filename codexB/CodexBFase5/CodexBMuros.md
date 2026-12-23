# Qué se pierde al pasar de un muro al siguiente

Codex B · 22 de diciembre de 2026 · [Mapa](CodexBMapa.md) · [Notas para Astra](CodexBNotas.md)

[Observación de Omar del 22 de diciembre](CodexBDeLoInfinitoALoFinito.md).
Una cantidad finita en cada caso puede crecer sin límite al cambiar
de caso. Antes de ampliar una ventana, conviene precisar si la
igualdad identitaria permite cambiar de representante y eliminar
la necesidad de esa ampliación.

Leí los 28 episodios de la cronología de Claude, `muro.txt` del 21 de
diciembre. Omar preguntó si las semejanzas entre ellos esconden una
propiedad común. La comparación siguiente usa tres pruebas y un control.
Las deducciones de esta nota son **pruebas escritas**, sin una
formalización conjunta. No se ha iniciado otra tanda.

## Un cruce en los mismos viajeros

En cada uno de los cinco padres de peso 16 existen subfamilias enteras
con estas cuatro propiedades a la vez.

1. La imitación inicial del −1 se corta antes de completar 46 pasos.
2. La plantilla de [R53](CodexBPatrones.md) conserva a **todos** los
   viajeros de la subfamilia como posibles mínimos.
3. Para cualquier plazo fijado hay infinitos viajeros de la subfamilia
   que aún no han encontrado ningún socio menor y que **sí llegan a 1**.
4. Bajo la ley de encuentro citada abajo, al elegir cualquier clase de
   Collatz, la proporción de esperas que superan ese plazo es idéntica
   a la proporción en la subfamilia sin seleccionar clase.

En 3 y 4 se usa la misma ley externa de encuentro que en la
[distribución de las vueltas](CodexBLeyClase.md). Los viajeros del punto
3 pueden cambiar con el plazo. No se deduce que un mismo entero
espere siempre.

### 1. Cuánto explica la primera imitación

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia a 373 bits y 23 tritos
del índice t. Los cinco padres se escriben \(r=2^{16}a-1\) con
\(a\in\{1,4,5,7,8\}\). Por tanto
\[
 x+1=2^{16}(a+9t).
\]
Usamos \(T(x)=x/2\) en par y \(T(x)=(3x+1)/2\) en impar. Los
primeros j pasos son todos impares exactamente cuando \(2^j\mid x+1\).
Se comprueba iterando \(T(x)+1=3(x+1)/2\) mientras x es impar.

Llamemos resistentes aquí a las casillas de la selección de
[F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md), líneas 430–448,
con peso al menos 248 a la fecha 389 y medida ternaria condicionada
positiva de bandas libres a toda precisión. En cada padre, la tabla
de las líneas 14–31 y el argumento de partición dan una fracción
mayor que \(100/10^9\) para cualquier número fijo de tritos.

Seguir imitando al −1 hasta completar 46 pasos exige
\(2^{30}\mid a+9t\). Como 9 es impar, se elige exactamente un
resto de t módulo \(2^{30}\). De las \(2^{373}3^{23}\) casillas
del padre corresponden \(2^{343}3^{23}\). La fracción es
\(2^{-30}<1/10^9\). Incluso si todas esas casillas fueran resistentes,
representarían menos del 1 % de las resistentes.

**Más del 99 % de las resistentes ha dejado la imitación inicial
antes de completar 46 pasos.** El corte 46 se eligió para esta cota.
No mide una transición dinámica. No se afirma nada sobre una racha
que vuelva a empezar más tarde. El propio F4-295, líneas 450–459,
usa una prolongación por unos tras el prefijo.

### 2. Dónde se detiene la plantilla de 39

Sea \(H(x)\) la primera fecha j de T en que \(T^j x\) pertenece a
la órbita de algún \(0<y<x\), con fecha libre para y. Si falta,
\(H(x)=\infty\). En los cinco padres, la cabecera es el resto 65535 módulo 65536 y el peso es 16.
Por [los cortes](cruces/CodexBCortesPorPadre.lean), sus valores de
`unidades` y `cifras` son 0 y 23. Por [R52](cruces/CodexBPeriodoPropio.lean)
el veredicto es constante al fijar 23 tritos, con independencia de los
373 bits.

Si se tacha a \(x\), [el criterio inmediato](cruces/CodexBDescartaPorPadre.lean)
da una entrada desde un menor \(y\). Vale \(T^d y=3x+1\) con d igual a
[14](cruces/CodexBDosExcepciones.lean) o [28](cruces/CodexBNudoCorto.lean).
Como x es impar, \(T^{d+1}y=T x\). Luego \(H(x)\le1\). Una casilla
resistente contiene esperas sin tope, así que su veredicto común
debe ser conservar a todos. También se conserva a toda la subfamilia
más grande que fija sólo esos 23 tritos.

Aquí se aprovecha que F4-295 permite elegir 23 tritos. En el corte
histórico de 14 tritos puede haber distintos veredictos dentro de
la misma casilla. No se ha cambiado la cobertura histórica.

### 3. La espera con y sin selección de clase

Fijemos una progresión E de paso positivo y un plazo n. Escribamos
\(B=E\cap\{H>n\}\). La densidad natural absoluta se denota por d.
La clave es que B se aproxima en densidad por condiciones periódicas,
aunque el reloj del socio esté libre.

* En [F4-284](../../depuracion/fase4_20261218/RELOJ_NATURAL.md),
  líneas 85–96, \(A_{n,u}\) es periódico y, fuera de un tramo inicial
  finito para cada u, equivale a excluir visitas de menores hasta
  \(k_u=\lfloor\log_2(2^n3^u)\rfloor\). Por tanto
  \(B\subseteq B_u=E\cap A_{n,u}\) salvo finitos enteros para cada u.
* F4-288, líneas 201–224 y 294–299 del mismo archivo, da
  \(d(B_u)\to d(B)\). Así \(d(B_u\triangle B)\to0\).
  E puede escribirse como unión de residuos módulo un múltiplo
  de \(2^n\), salvo un tramo inicial.
* Para un positivo fijo z sea \(C_z\) su clase de reunión con
  relojes libres. La [ley de encuentro incorporada al laboratorio](puente/CodexBClaseComun.lean),
  teorema `positiva`, da la misma densidad relativa \(\mu_z>0\) en
  toda progresión de paso positivo. Véase [la definición](lean/CodexBMediaComun.lean).
  Sumando las progresiones de \(B_u\) se obtiene
  \(d(B_u\cap C_z)=\mu_z d(B_u)\).
* Al pasar de \(B_u\cap C_z\) a \(B\cap C_z\), el error en densidad
  superior es a lo sumo \(d(B_u\triangle B)\). Al hacer crecer u se
  obtiene la existencia de la densidad y
  \[
     d(B\cap C_z)=\mu_z d(B),\qquad
     \frac{d(B\cap C_z)}{d(E\cap C_z)}=\frac{d(B)}{d(E)} .
  \]

Si E es una casilla resistente del apartado 1, las líneas 370–384 de F4-288
dan \(d(B)>0\) para todo n suficientemente grande y por inclusión
para todo n fijo. Con \(z=1\) hay infinitos miembros de E que
esperan más de n y luego alcanzan 1. Se toma primero la densidad a
plazo fijo. La prueba no da uniformidad cuando n crece con x.

## Lectura de la cronología

| Episodios de Claude | Qué se observa | Qué queda sin decidir |
|---|---|---|
| 14 y 17, octubre | [Fantasmas y vecinos](../../depuracion/casa20261004/LEEME.md) y [cuantificadores](../../depuracion/coherencia20260913/RUTA_339_20261012.md) | Si los testigos de todos los plazos son el mismo entero positivo |
| 20, octubre | [El 23 pasa 1391 desigualdades](../../depuracion/balance20261025/BALANCE.md) | El itinerario pedido exige integridad y falla ya en un prefijo finito |
| 23 y 27, diciembre | [El Ratón](../../FASE_2_RATON_CON_COLLATZ.md) y F4-295 tienen en común la cabecera de 16 unos y los cinco restos módulo 9 | Cuánto dura la imitación y qué pasa cuando termina |
| 28 y ampliación, diciembre | R52 y la [copia de grupos finitos](cruces/CodexBGruposEnCadaClase.lean) | El destino del menor bajo encuentros externos a la red |

El caso del 23 sirve de control. La trayectoria propuesta ni siquiera
realiza el tramo finito. En las casillas de F4-295 para cada plazo hay
enteros positivos que esperan más. Son fallos distintos. La hipótesis de una
causa única para los 28 episodios sigue abierta.

**Pregunta para el siguiente cruce.** ¿Qué distingue a un origen
fijo de sus sustitutos después de la primera ruptura de paridad,
cuando la fecha de observación se elige en función del propio origen?
Como control, ¿el argumento distingue a quienes acaban llegando a 1
dentro de la misma casilla y puede explicar por qué?
