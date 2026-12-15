# Ratón y Leonas · Si conociéramos todas las fechas, ¿qué cerraríamos?

15 de diciembre de 2026 · [Las tres preguntas de Omar](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda) · [Prueba en Lean](CierreFechas.lean) · [Los 6800 padres](QUINCE_MENOS.md)

**Una fecha finita de reunión con un menor para cada positivo pendiente cerraría Collatz.** Para ese fin es indiferente si es la primera. La parte difícil es que no falte ningún origen. Una lista que diga en qué fecha se reúne cada uno de los que ya sabemos que se reúnen puede dejar sin respuesta precisamente el caso que importa.

## El orden de las preguntas

| Qué sabríamos | Qué quedaría cerrado |
|---|---|
| Para cada fecha grande hay orígenes con primera reunión afín en esa fecha | Esos orígenes tienen reducción y se excluye un plazo uniforme. |
| En cada padre hay algún origen con reunión | Una parte de cada padre tiene reducción. Otro índice del mismo padre puede seguir abierto. |
| Para cada origen de una familia hay una fecha con reunión con un menor | Toda esa familia se reduce. Para concluir la llegada a 1 hay que controlar también los destinos. |
| Para cada origen de los 6800 padres hay una fecha con reunión con un menor | La [reducción exterior](QuinceMenos.lean) abarca el resto de los positivos mayores que 1. La inducción concluye Collatz. |

En la primera fila se exige que las fechas sean primeras para excluir un plazo común. La tercera fila también puede bastar si otras identidades probadas convierten los enlaces de esa familia en un descenso para todos. Hay que dar esos caminos.

## La equivalencia con la visita afín

Usamos T(n)=n/2 en pares y (3n+1)/2 en impares positivos. Seguimos después de 1. El peso w cuenta las entradas impares desde 0 hasta h−1. Escribimos F(n,h) si existen b,B,j naturales tales que para todo t≥0

    b+Bt < n+9·2ʰt,    Tʲ(b+Bt)=Tʰ(n+9·2ʰt).

El visitante es positivo porque T conserva los positivos y fija el cero. Los dos relojes pueden ser distintos. El mapa clásico C hace 3n+1 en el impar. T junta ese paso y la división siguiente. Ambos tienen la misma propiedad de llegada a 1.

**Teorema.** Collatz equivale a que para todo n≥2 con n módulo 589824 en [la lista pendiente](QuinceMenos.lean) exista h finito con F(n,h).

* Si hay F, usar t=0. El origen se reúne con un positivo estrictamente menor. Fuera de la lista ya tenemos esa reducción. Un menor contraejemplo tendría que compartir futuro con alguien que llega a 1, lo que es imposible.
* Si todos llegan a 1, para cada n≥2 hay un h con X=Tʰ(n)<n. La fórmula de T da 3ʷn≤2ʰX, luego 3ʷ<2ʰ. Se puede tomar b=X, B=9·3ʷ y j=0. La fórmula trasladada da el encuentro y la desigualdad de pendientes conserva el orden para todo t.

Esta segunda dirección permite que la fecha sea la del propio descenso. Para avanzar sin presuponer la llegada a 1 buscamos también enlaces mientras el camino sigue arriba.

## La precisión que conviene exigir

Para cada padre y cada plazo L existen orígenes tan grandes como se quiera con un enlace físico a un menor, sin F hasta L inclusive. Es la consecuencia de [espera29](EsperaVeintinueve.lean) con s=109. Por tanto, pedir un tope fijo de F por padre es imposible. Una regla de longitud finita sí puede producir fechas distintas y arbitrariamente grandes. Una fecha de F tampoco es necesariamente la fecha del primer encuentro físico.

En [los cinco restos](CINCO_EXTREMOS.md) se encontró una progresión por fecha y resto. El término de 9m−8n en esas construcciones vale 7, −17, 15, 27 o −33 en los restos 7, 1, 6, 0 o 3, respectivamente. En [los treinta prefijos](TREINTA_CALENDARIOS.md) se cubrieron diez filas completas y media fila en cada una de las otras veinte. El incremento neto fue de unas 0,0004 unidades porcentuales en los 6800 padres. El interés de conocer el primer instante ahí es localizar qué impide usar una sola fórmula en la otra mitad.

La cifra del [4 %](RECUPERA_FRACCION.md) tiene otra población. En cada horizonte H≥25 se cuentan las clases que han mantenido la pendiente al menos uno en todos los prefijos. Sólo se acreditaban las reuniones afines hasta 25. Una cota uniforme para esa fracción permite comparar métodos. Mientras deje un resto abierto, incluso una fracción que tienda a uno exige un argumento para las excepciones. Además, que una pendiente sea menor que uno garantiza descenso para los índices suficientemente grandes de la progresión. Los índices pequeños requieren su propia comprobación.

## Comprobación

Con los módulos de [MesetaUniversal](MesetaUniversal.lean), [Vigentes](Vigentes.lean) y DescensoRamas de Ratón en LEAN_PATH, compilar [UnaClase](UnaClase.lean) y [CierreFechas](CierreFechas.lean). Lean 4.32.2 verifica mapas, bajar, bastaFecha y sinPlazo. Los listados de axiomas usan a lo sumo propext, Classical.choice y Quot.sound. La equivalencia deja abierta la existencia de una fecha para cada origen.
