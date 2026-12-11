# Vicuñas. Una caída por 64 y el retorno al mínimo

Sea T el atajo positivo de Collatz, con T(n)=n/2 en pares y T(n)=(3n+1)/2 en impares. Escribimos A para los positivos congruentes con 3 módulo 24. Llamemos P₆₄ a la condición de que, desde cada a∈A con a≥64, algún iterado y cumpla 64y≤a.

**Si vale P₆₄, toda trayectoria positiva entra en un ciclo.** En cada componente ajena al 1, su menor entero coprimo con tres estaría en ese ciclo y pertenecería a las clases E que figuran abajo. Sigue abierta la demostración de P₆₄. Hay además una condición de descenso equivalente a Collatz que sólo endurece P₆₄ en un conjunto explícito de orígenes.

## El menor de una componente

Dos enteros pertenecen a la misma componente cuando sus órbitas comparten un sitio a relojes posiblemente distintos. Es una equivalencia, por el [empalme de trayectorias](PRIMERAS_INTERSECCIONES.md). Toda componente contiene una unidad módulo tres. Basta dividir los pares iniciales y dar un paso desde el primer impar. Desde una unidad todos los pasos conservan la condición de unidad.

Tómese una componente ajena al 1 y sea b su menor unidad positiva. El [certificado de 8384 clases](COBERTURA_TERNARIA_ADAPTATIVA.md) asigna a b un origen a(b)∈A en la misma componente. Los tres primeros miembros de A, 3, 27 y 51, llegan al 1. Por ello a(b)≥75. Todo valor posterior al inicio de a(b) es una unidad de la componente y vale al menos b.

En cada clase del certificado la función a(b) es afín. La revisión exacta de sus pendientes da dos posibilidades. Fuera de E se tiene a(b)<64b en toda la clase. La desigualdad se comprueba en el primer representante y su pendiente es menor que 64. Allí P₆₄ obligaría a alcanzar una unidad menor que b. Dentro de E se tiene a(b)=64b+35. Entonces P₆₄ obliga a alcanzar exactamente b. La desigualdad 64y≤a siempre exige al menos un paso.

Para b=12k+7, el origen 64b+35=768k+483 da dos pasos impares y seis pares. Los nueve valores, incluido el inicial, son

    768k+483, 1152k+725, 1728k+1088, 864k+544, 432k+272,
    216k+136, 108k+68, 54k+34, 27k+17.

Todos superan b. El último es también T²(b), pues T(b)=18k+11. La llegada a b que exige P₆₄ debe por tanto ocurrir después del encuentro. Si ocurre en el paso r desde a(b), entonces T^(r−6)(b)=b con r>8. La componente completa entra en ese ciclo, pues cada órbita de ella se reúne con la de b. En la componente del 1 todas las órbitas alcanzan el 1. Esto demuestra la afirmación para todos los positivos.

## Dónde hace falta un escalón adicional en este certificado

Para pertenecer a E se requiere b≡7 módulo 12 y al menos una de las condiciones de esta tabla.

| Módulo | Restos de b |
|---:|---|
| 81 | 40, 67 |
| 243 | 187 |
| 729 | 106, 151, 313, 556 |
| 2187 | 1321, 1366, 2095 |
| 6561 | 2050, 6424 |

Las clases de E ocupan exactamente 236 de los 26244 residuos, una densidad natural de 59/6561 entre todos los positivos. La imagen 64E+35 ocupa la fracción 59/17496 de A. La tabla describe la elección de visitante en este certificado. Otro visitante podría dar una caída estricta en alguna de esas clases.

**Collatz equivale a la siguiente regla en A.** Desde cada a∈A con a≥64 se alcanza y≤⌊a/64⌋. Si además a=64b+35 con b∈E, se exige y≤b−1. Bajo Collatz el 1 satisface todos los techos, pues el primer b de E es 67. A la inversa, en una componente ajena al 1 ambas ramas obligarían a alcanzar una unidad menor que su mínimo. Para excluir la fuga a infinito basta la regla ordinaria P₆₄.

El [cotejo entero](cotejar_escalon_sesenta_y_cuatro.py) comprueba las 8384 clases, contrae su unión periódica y contrasta los 12 cilindros de la tabla con todos los residuos del período. La [salida](evidencia_escalon_sesenta_y_cuatro.txt) conserva las masas exactas. [Lean](VicunasEscalonSesentaYCuatro.lean) certifica el prefijo y la implicación desde el suelo b y la caída por 64 hasta un período positivo, para todo k. El argumento por componentes y la reconstrucción de la tabla tienen prueba escrita y verificación entera. La [familia reducida de semillas](SEMILLAS_DE_INTERSECCION.md) permite exigir la regla sólo en una parte de A de densidad cero.
