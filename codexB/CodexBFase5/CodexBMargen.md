# Qué cuesta reunir a dos viajeros · R20–R22

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) ·
[Relaciones](CodexBRelaciones.md) · [Dos relojes](CodexBSegundoReloj.md)

**Pregunta de Fase 5.** Fijemos un viajero z. Otro viajero x se
encuentra con él. ¿Cuánta diferencia entre los dos recorridos es
inevitable, por mucho que se cambie el lugar del encuentro?

Contamos dos cosas en cada trayecto. Primero, los pasos del atajo T,
que divide entre dos también después de cada paso impar. Segundo,
cuántos de esos pasos empiezan en un impar. De las dos diferencias
absolutas tomamos la mayor. B es su valor mínimo entre todas las citas.
Se permite seguir después de llegar al 1.

**Resultado demostrado en Lean.** Sea z positivo y fijo. Al mover x
dentro de la clase de z, en cualquier progresión aritmética fija de
paso positivo, casi todos los x satisfacen la fila que corresponde a z.

| Destino de z | Banda del menor margen B | Límite en densidad de \(B\log(4/3)/\log x\) |
|---|---|---|
| Llega al 1 | \(10^B<x\) | 0 |
| Entra en otro ciclo | \(x<10^B<x^2\) | \((2W-H)/(H+W)\), entre \(1/8\) y \(1/5\) |
| Nunca se repite | \(x^{16}<10^B<x^{17}\) | 2 |

H cuenta las divisiones y W los pasos impares de una vuelta mínima
del ciclo clásico. Las tres bandas caracterizan también el destino
en el sentido inverso, exigiendo la propiedad para casi toda la clase.
En las tres filas B supera cualquier constante fija en densidad.
En la primera crece más despacio que las cifras de x.

**Alcance.** Raíz → cualquiera de los 6800 padres \(r+589824t\) →
cualquier subfamilia obtenida fijando j bits y k tritos adicionales
del parámetro t, con j y k fijos. La proporción de excepciones entre
los x de la clase tiende a cero. La clase tiene densidad positiva
en cada progresión. No se da un corte a partir del cual cada x cumpla
la banda. Siguen abiertas la existencia de las dos últimas clases
y la conjetura de Collatz.

## R20 · Dónde queda el margen fijo si hay fuga

En un encuentro \(T^d x=T^e z\) escribamos \(w_d(x)\) para el número
de entradas impares. Sean \(u=d-e\), \(v=w_d(x)-w_e(z)\). Si z nunca
repite un valor, tampoco lo hace x. Todas las reuniones tienen el
mismo par \((u,v)\). Se ve prolongando dos citas hasta alinear el
recorrido de x. Una diferencia de fechas sobre z daría una repetición.
La suma de pesos en las dos prolongaciones recupera v.

Además, por [la cota de Fase 4 en una cima](lean/CodexBAlturaPrecio.lean),
al prolongar el trayecto común hasta un récord de z obtenemos

\[
3^{w_d(x)}x\,2^e\ \le\ 3^{w_e(z)}2^{620} z\,2^d .
\]

Los pasos comunes se cancelan. Si \(|u|,|v|\le b\), entonces
\(x\le 2^{620}6^b z\), y también \(z\le 2^{620}6^b x\).
Para un z fijo queda una lista finita. R18 sólo daba densidad cero
sin hipótesis sobre la órbita.

[Prueba del techo](cruces/CodexBBandaFuga.lean) ·
[Invariancia en fuga y definición del mínimo](cruces/CodexBMargenMinimo.lean).
La definición auxiliar de Lean vale 0 fuera de la clase. Se exige
pertenecer a la clase al usarla.

## R21 · Una cita que siempre tiene la misma escala

Sea \(\alpha=\log(4/3)\) y \(L=\log x/\alpha\). Para casi todo x
de la clase existe una cita con
\(u=2L+o(L)\) y \(v=L+o(L)\), con independencia del destino.
Aquí \(o(L)\) significa error relativo arbitrariamente pequeño en
densidad natural. El argumento combina dos fuentes.

1. El resultado `CollatzLocal.first_descent` del proyecto de Banthia
   sitúa la primera bajada del mapa clásico C bajo un umbral lento F
   en \(3L+o(L)\) pasos. Para el uso preciso de ese resultado, véanse
   [la instancia](cruces/CodexBEscalaFechaPeso.lean) y
   [las dependencias comprobadas](CodexBPruebas.md).
2. La primera bajada se produce al dividir. Si ocurre en la fecha d
   de T, con w impares, la fecha clásica es \(d+w\) y el valor es y.
   Fase 4 controla los términos \(+1\) acumulados antes del primer
   cruce. En particular
   \(0\le\log y+d\log2-w\log3-\log x\le928\).
   Las dos ecuaciones separan \(d=2L+o(L)\), \(w=L+o(L)\).
   [Prueba del cruce](cruces/CodexBCruceDescenso.lean).

**Por qué sirve para el z elegido.** Con un presupuesto
\(\varepsilon\log x\) para cada viajero, F es el menor entre x y el
primer entero i que excede el presupuesto o que pertenece a la clase
de z sin poder reunirse a tiempo con él. Cada i fijo deja de impedir
el paso al crecer x. Por eso F tiende a infinito y todo y menor que F
de la clase admite una reunión corta con z. El umbral se usa para
demostrar existencia. No se presupone un método para decidir la clase
de i. [Umbral](cruces/CodexBUmbralEncuentro.lean) ·
[Perfil de la cita](cruces/CodexBPerfilEncuentro.lean) ·
[Excepciones relativas](cruces/CodexBCasiEnClase.lean).

## R22 · Qué pueden borrar las vueltas de un ciclo

Si hay ciclo, una vuelta equivale a H pasos de T con W impares.
Para el mismo par x,z, la cantidad

\[
J=Wu-Hv
\]

**es idéntica en todas las citas**. Para verlo, se cruzan dos citas
alineando las fechas de x. Una repetición de z con s pasos y t
impares tiene \(sW=tH\). Basta avanzar hasta donde se pueden dar
ambas vueltas y repetirlas hasta la misma longitud sH.
[Traducción de C a T](cruces/CodexBVueltaAtajo.lean) ·
[Invariante](cruces/CodexBInvarianteEncuentro.lean).

Pongamos \(P=H+W\). Toda cita cuesta al menos \(|J|/P\). Una vez en
el ciclo, se pueden dar vueltas extra en uno u otro lado. Cada vuelta
cambia \(u+v\) en P. Así se llega a \(|u+v|\le P\) y, usando
\(Pu=J+H(u+v)\), \(Pv=W(u+v)-J\), queda

\[
 |J|\ \le\ PB\ \le\ |J|+P^2 .
\]

[Redondeo](cruces/CodexBRedondeoEncuentro.lean) ·
[Conclusión en densidad](cruces/CodexBEscalaCiclo.lean).
En R21, \(J=(2W-H)L+o(L)\). Si el ciclo es el del 1, la vuelta
\((H,W)=(2,1)\) cancela el término principal. Si es otro, todo
impar suyo es al menos 7 porque 1, 3 y 5 llegan al 1. Por tanto
\(3^W\le 2^H\le(22/7)^W\). Como \(2^3<3^2\) y
\(22^3<7^3\,2^5\), se obtiene \(3W<2H\), \(3H<5W\).
Esas desigualdades dan el intervalo abierto de la tabla.

[Separación de los ciclos](cruces/CodexBBrechaCiclo.lean) ·
[Unicidad y tres límites](cruces/CodexBTricotomiaMargen.lean).
El paso a cifras usa sólo
\((4/3)^8<10<(4/3)^{10}\) y \(10^2<(4/3)^{17}\).
[Comparaciones exactas](cruces/CodexBCifrasMargen.lean) ·
[Equivalencias](cruces/CodexBTresBandas.lean).

La separación distingue tres consecuencias de la dinámica. Para
resolver Collatz por aquí faltaría forzar la primera banda para
todo z positivo sin suponer su llegada al 1.
