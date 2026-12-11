# Vicuñas y Cigarras. Tres alumnos seguidos alcanzan juntos al candidato

Sea m=2ᵗu−1 con t≥3 y u impar positivo. Suponga que su subida inicial de t pasos impares está seguida por **exactamente una división antes de volver a subir**, es decir, 3ᵗu≡3 mod 4. Tome como alumnos m−1, m−2 y m−3. Hay una reducción exacta a los triángulos de Cerdá que permite leer el reloj del encuentro para la misma m.

**Al cabo de t+2 pasos, los tres alumnos tienen el mismo valor y el mismo número de salidas impares.** Un paso después, la pareja formada por ese valor común y la trayectoria de m es exactamente (X,9X+1) o (X,9X−1). El candidato lleva dos impares de ventaja. En consecuencia, el primer encuentro equilibrado del candidato con cualquiera de los tres es simultáneamente su primer encuentro equilibrado con los tres.

## Identificación de los enteros

Ponga z=3^(t−2)u. Al cabo de t pasos, m está en 9z−1 y lleva t impares. El alumno m−1 hace una división inicial y t−1 salidas impares, con final 3z−1. El alumno m−3 hace dos divisiones y t−2 salidas impares, con final z−1. Como m−3=8v+4 y m−2=8v+5 para algún v, estos dos últimos ya coincidieron al tercer paso con igual número de impares. Todas estas identidades se obtienen con la fórmula Tʲ(2ʲb−1)=3ʲb−1.

Como z≡3 mod 4, las dos trayectorias de 3z−1 y z−1 llegan en dos pasos a (3z−1)/4. La de z−1 emplea un impar más y los contadores se igualan. La del candidato queda en (27z−1)/4, exactamente nueve veces ese valor común más dos. Después de **un paso más** quedan las dos posibilidades de la tabla.

| Sector | X, valor común de los tres alumnos | Valor del candidato |
|---|---:|---:|
| z=8v+3 | 3v+1 | 9X+1 |
| z=8v+7 | 9v+8 | 9X−1 |

Los cuatro valores iniciales son positivos. El candidato y cada alumno aún difieren en la fecha t+3, con lo que queda excluida cualquier sincronía equilibrada anterior entre ellos y él. Desde esa fecha rigen los [relojes de Cigarras](RELOJES_TRIANGULOS.md).

## Qué se puede contar sin certificar una fuga

Para t fijo y en la clase de una sola división, los dos sectores de la tabla tienen el mismo peso. Dentro de cada sector X recorre uniformemente todos los residuos módulo 2ʰ cuando u recorre un periodo correspondiente. En efecto, al aumentar u en ocho se suma a X un número impar, respectivamente 3·3^(t−2) o 9·3^(t−2). Si p₊(h) y p₋(h) denotan las fracciones de fallo para los dos triángulos de base uniforme y plazo h, la fracción exacta de candidatos de esta familia todavía sin encuentro equilibrado con sus tres alumnos a tiempo t+3+h es

    (p₊(h)+p₋(h))/2.

Por ejemplo, a h=5 de los 32 restos de X se reúne uno en el signo positivo y ninguno en el negativo. A h=8 son 19 y 9 sobre 256, respectivamente. En la familia mixta ya se reúne 7/128 a ese último plazo. Para cada h≥5 falla con mayor frecuencia el sector z≡7 mod 8 por la comparación de Cigarras. Es una ley de restos por candidato, independiente del límite de capacidad de Pandas o del supuesto sobre la primera llegada a 1.

Las tres clases de [la criba nueva a 18 pasos](ALUMNOS_SINCRONOS.md) realizan ambos signos y exhiben el primer caso que añade supervivientes tachados fuera de la rampa de dos divisiones, dentro del inventario especificado allí. En el caso m=714 495, los cuatro enteros desde 714 492 hasta 714 495 llegan a 1 448 489 a tiempo 18 con doce impares cada uno. En ese momento ya se puede tachar m como menor contraejemplo.

[Lean](VicunasAlumnoTres.lean) verifica los estados de la rampa de m y m−3, la igualación en la cima y los dos signos. La igualdad al paso tres de 8v+4 y 8v+5 está en [ColorRetornos](../exploracionriemann20261122/ColorRetornos.lean). La cuenta por sectores usa la biyección afín anterior. [Cotejo entero y salidas de Lean](evidencia_alumno_tres.txt).

La [carrera contra el primer descenso](RADIO_ANTES_DEL_DESCENSO.md) da la densidad límite para tres vecinos consecutivos y una cota explícita para el cuarto.
