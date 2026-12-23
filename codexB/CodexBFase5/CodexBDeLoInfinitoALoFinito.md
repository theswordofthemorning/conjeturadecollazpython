# De lo infinito a lo finito por igualdad identitaria

**Omar Said · Idea rectora de la fase 5 · 22 de diciembre de 2026**  
Registro y desarrollo matemático de Codex B.
[Inicio](README.md) · [Conversación de fase 5](../../fase5.md#qué-quedó-demostrado-sobre-la-igualdad-identitaria)
· [Plan de trabajo](CodexBPlanDeAtaque.md)

## La idea de Omar

> aqui lo importante es la igualdad identitaria que hace basicamente una cosa (que no dijiste en el paper) convierte lo infinito en finito , si logra hacer eso collatz no se resuelve pero queda drasticamente reducido. dentro de esa reduccion y a la misma vez que "surge" la reduccion , surge tambien como consecuencia la respuesta , la comprobacion , el contraejemplo, o la resulucion que sea.

Fragmento literal del mensaje de Omar a Codex B, al compartir su
conversación con Claude Code. Se conserva como principio de
investigación. El alcance global de esa reducción sigue abierto.

Omar propone buscar qué puede eliminarse **sin perder la respuesta**.
Imagina que al reducir ya quede registrada la razón por la que se
podía quitar cada caso. Si una clase se reúne con una conocida, esa
reunión es precisamente lo que necesitamos para transferirle su
destino. Si queda una clase diferente, importa qué certifica que es
diferente. Si lo único que sabemos es que no hubo reunión hasta una
fecha, el caso sigue abierto.

El mismo obstáculo puede aparecer con un porcentaje de cobertura,
al recortar un árbol, al fijar una ventana temporal o al limitar el
número de enlaces. En los cuatro casos puede quedar trabajo sin
cota. La afirmación de que ocurre en **toda** vía imaginable es una
intuición de Omar, sin un teorema de imposibilidad general. La red
de 45 es un instrumento que permite someter la idea a prueba.

## La pregunta que debe sobrevivir al recorte

Escribimos \(a\sim b\) cuando sus trayectorias se encuentran, con
tiempos posiblemente distintos. Un paso más mantiene la clase. Por
eso a y b tienen el mismo valor para toda propiedad invariante por
un paso. El recíproco se obtiene tomando como propiedad pertenecer
a la clase de a. [La equivalencia está demostrada en Lean](../../depuracion/raton20261212/IgualdadIdentitaria.lean#L129).

Una sola identificación tiene ya alcance infinito. Todos los
enteros \(2^k a\), para \(k\ge0\), representan la misma clase que a.
Dos ramas que entran en una V permiten hacer el mismo reemplazo
desde el encuentro. Y una identidad con índices libres puede dar
infinitas reducciones a la vez. Ejemplo de la raíz en el árbol de los
6800 padres, [con las dos fechas y los índices](CodexBPlanDeAtaque.md#la-pizarra-que-ya-se-puede-usar),

\[
P_{327679}(23+3^7 n)\sim P_{34459}(22+2^{11} n).
\]

Aquí hay siete tritos bajo el primer padre y once bits bajo el
segundo. El de la derecha es menor para todo n natural. Un solo
argumento excluye como mínimo de clase a todos los de la izquierda.

## Cuatro preguntas distintas

| Qué se hace finito | Qué se conserva | Qué queda pendiente |
|---|---|---|
| Una descripción con parámetros | Todas las sustituciones que la fórmula acredita | Puede haber infinitos índices en el lado de destino |
| Una lista de patrones, como [los 39](CodexBPatrones.md) | El veredicto del filtro especificado | Probar qué ocurre fuera de ese filtro |
| Un mapa que reconoce a un viajero individual | Su valor exacto al romperse el orden de pendientes | Puede cambiar el radio al cambiar el viajero |
| Una lista de representantes de **todas** las clases | Toda propiedad invariante, entre ellas llegar al 1 | Justificar exhaustividad y decidir lo que queda en la lista |

Para el último renglón bastaría un conjunto finito explícito F de
positivos y una prueba de
\[
           \forall x>0\quad\exists y\in F,\quad x\sim y .
\]
Entonces Collatz equivale a que todos los y de F lleguen al 1.
Si además F incluye al 1 y se certifica que dos representantes
distintos jamás se encuentran, queda certificado un contraejemplo.
La mera finitud no garantiza un plazo efectivo para resolver esos
casos. En particular, dos representantes aún sin unir pueden resultar
ser la misma clase.

## Cómo se aplica al mapa de las V

En la red de 45 se conserva la [igualdad de clase completa](cruces/CodexBUmbralExacto.lean#L31)
al encadenar encuentros. Una bola guarda el orden, los padres, las
fechas, los pesos y los enlaces internos. Cuando se ocultan los
enteros, parecerse en la bola todavía no basta para identificarlos.

**Demostrado en Lean.** [R124](cruces/CodexBUnoOInfinitos.lean#L30)
distingue exactamente dos posibilidades. Una discrepancia entre el
orden de los puntos y las pendientes de las rutas permite reconstruir
el viajero único. Mientras todos concuerdan, existen centros con la
misma vista arbitrariamente altos en cada clase. Si la vista tuviera
dos centros, ya tendría infinitos. Para cada viajero llega el primer
radio de reconstrucción, que llamamos \(\rho(x)\).

Este resultado hace finita la identificación de cada viajero.
El siguiente recorte aprovecha la igualdad identitaria **antes**
de exigir una cota uniforme. Sea

\[
 F_R=\{y\text{ de los 6800 padres}:\rho(y)\le R\}.
\]

Cada \(F_R\) es finito. Para todo x positivo se busca algún
\(y\sim x\) en esa lista. Sería inútil exigir que el propio x
cupiera en ella. El problema global pasa a ser si hay un único R
suficiente para representar todas las clases. La diferencia es el
orden de las elecciones,

\[
 \underbrace{\forall x>0\;\exists R\;\exists y\in F_R:\;x\sim y}_
              {\text{un radio para cada caso}}
 \quad\longrightarrow\quad
 \underbrace{\exists R\;\forall x>0\;\exists y\in F_R:\;x\sim y}_
              {\text{un radio para todas las clases}} .
\]

La flecha es el objetivo. Intercambiar los cuantificadores sin una
prueba perdería precisamente el caso que queríamos conservar.

## Qué hay que entregar junto con una reducción

1. El conjunto inicial y la pregunta que queremos decidir.
2. El representante o la fórmula y la evidencia que permite pasar
   la respuesta al original en ambos sentidos.
3. Un argumento de terminación o una descripción exacta de lo que
   sigue pendiente, incluidos los índices sin cota.
4. Un control de exhaustividad. Al declarar dos casos distintos,
   una razón matemática que descarte una reunión más tardía.

Se registra en el laboratorio de Codex B como criterio para elegir
la siguiente prueba y como aclaración para un futuro manuscrito.
El artículo ya depositado permanece sin cambios.

## R125 · Qué se obtuvo al aplicar la propuesta

Omar volvió a insistir en que la red pulida no dejara fuera a nadie.
Conviene separar el módulo de partida, los padres y las clases.
589824 cuenta residuos. Hay 6800 padres conservados en el recorte.
La cantidad de clases de igualdad identitaria permanece abierta.

**Demostrado en Lean.** Para **todo** positivo x
[existe un viajero de la red que se reúne con x](cruces/CodexBUmbralExacto.lean#L34).
En la red, [la conexión por enlaces de 45 y la igualdad identitaria
son equivalentes](cruces/CodexBUmbralExacto.lean#L31). La longitud
de la cadena es libre. Esto resuelve la cobertura de la red completa.
La cobertura por una lista finita en su interior es el otro problema.

Sea \(\rho(y)\) el primer radio que identifica al viajero y y
\[
   b(x)=\min\{\rho(y):y\sim x,\ y\text{ pertenece a la red}\}.
\]
[El mínimo existe y es invariante](cruces/CodexBRepresentantesFinitos.lean#L55).
\(\rho(y)\) puede ser arbitrariamente grande [en cualquier clase](cruces/CodexBPrimerRadioDeClase.lean#L84),
incluida la del 1. El paso de \(\rho\) a b es el lugar exacto donde
usamos la libertad de cambiar de representante.

[Cada lista \(F_R\) es finita](cruces/CodexBRepresentantesFinitos.lean#L31).
Con \(N=45(R+1)\), sus miembros son menores que
\(6^N(3^N+2^N)\). La cota permite enumerar en principio, aunque es
demasiado grande para una búsqueda directa. [El orden de las rutas](CodexBUnoOInfinitos.md)
decide la pertenencia a la lista con información finita.

Son equivalentes las siguientes afirmaciones.

1. Hay finitas clases de igualdad identitaria entre los positivos.
2. Existe R tal que \(F_R\) contiene al menos un representante de cada clase.
3. Existe R tal que, para todo viajero y con \(\rho(y)>R\), se puede
   sustituir y por un viajero \(z\sim y\) con \(\rho(z)<\rho(y)\).
4. Existe R tal que el **único nivel exacto**
   \(E_R=\{y:\rho(y)=R\}\) contiene al menos un representante de cada clase.
5. En 3 se puede pedir \(\rho(z)=\rho(y)-1\).

[1 a 3](cruces/CodexBRepresentantesFinitos.lean#L75) ·
[4 y 5](cruces/CodexBNivelesDeIdentidad.lean#L80).
En 3 y 5 se permite que z sea un entero mayor y que el camino a z
tenga desvíos a otros niveles. Exigir un vecino inmediato sería
una restricción adicional.

La razón de 4 y 5 es que [en un enlace](cruces/CodexBNivelesDeIdentidad.lean#L40)
el radio de identificación cambia como máximo una unidad. Una
discrepancia del orden se puede mirar desde el vecino añadiendo
un enlace común a ambas rutas. Al hacerlo, a ambos logaritmos se
les suma el mismo número. Por tanto, si una clase aparece por
primera vez en b, [está presente en cada nivel desde b en adelante](cruces/CodexBNivelesDeIdentidad.lean#L68).
El viajero que representa a la clase puede cambiar en cada nivel.

**Qué decide el recorte.** Si se acredita la cobertura para un R,
[Collatz se reduce a las llegadas al 1 de los miembros de la lista](cruces/CodexBRepresentantesFinitos.lean#L101).
En la clase del 1 el 159 ya se identifica a radio cero por dos
visitas al 2. [El primer radio de esa clase vale cero](cruces/CodexBPrimerRadioDeClase.lean#L46).
Cualquier otra clase empezaría por encima de 11, o por encima de
1268981416 con la [premisa externa](CodexBCuantoMapa.md).
[Para R entre 0 y 11](cruces/CodexBPrimerRadioDeClase.lean#L72),
probar el descenso de radios ya equivale a Collatz. Aquí se cumplen
las dos partes que pedía Omar si se logra el descenso. Se reduce y
se obtiene a la vez la decisión sobre los representantes restantes.

## R126 · Qué separa dos clases al mirar todos sus mapas

Llamamos perfil a radio R al conjunto de todas las vistas de radio R
que se realizan en una clase. Una vista puede registrarse mostrando
uno de sus ejemplos. Se comparan perfiles de clases enteras, sin
exigir que los centros sean los mismos.

* Si \(\rho(a)>R\), la vista de a aparece en toda clase. Si
  \(\rho(a)\le R\), aparece sólo en su clase y sólo desde a.
  [Prueba](cruces/CodexBPerfilDeUnaClase.lean#L33).
* [Las diferencias entre perfiles se concentran en la lista finita](cruces/CodexBPerfilDeUnaClase.lean#L43).
  Basta saber qué elementos de \(F_R\) pertenecen a cada clase.
* [Dos clases distintas tienen el mismo perfil](cruces/CodexBPerfilDeUnaClase.lean#L61)
  si y sólo si todavía ninguna tiene representante en \(F_R\).
  Por tanto, hay como máximo un grupo de clases que sigue sin
  distinguirse, el de las que aún no han aparecido.
* [Un solo radio separa todos los perfiles si y sólo si hay finitas
  clases](cruces/CodexBPerfilDeUnaClase.lean#L82). Si el grupo pendiente
  tiene a lo sumo una clase, añadir un representante de ella basta.

La dificultad está localizada. La lista de posibles diferencias es
finita y se puede construir. Decidir que una clase jamás visita
un punto concreto de la lista puede seguir exigiendo un argumento
sobre el futuro entero. Aún no está probado que un solo R cubra a
todas las clases, ni que exista una clase ajena al 1.
