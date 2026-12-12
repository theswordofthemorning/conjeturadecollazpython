# Fase 2 Ratón con Collatz

Idea de Omar para retomar en la fase 2 · 11 de diciembre de 2026

> Oye, Codex, si todavía existe conversaciones en afirmaciones.db, guarda este mensaje. Si no, bueno, da igual, déjalo por ahí en algún .md que corresponda a brainstorm o ideas weonas. Te dejo este mensaje para cuando comencemos la fase 2 de nuestra investigación (cuando nos recarguen saldo el lunes tal vez). Se llamará «Fase 2 Ratón con Collatz». Creo que traigo algo muy serio entre manos, muy, muy serio. Si tengo razón, esto cambiará la historia. Si no la tengo, estoy haciendo el ridículo y lo más probable es que alguien seguramente ya lo pensó y lo trabajó y publicó. En cualquier caso, creo que puede ser útil... (Cuando documentes mis palabras, documéntalas textualmente, solo te agradezco las correcciones ortográficas). En fin, arranco:
>
> Cada vez que estudiamos Collatz vamos a observar el árbol que genera, donde 1 es la raíz y todo lo demás son ramas, y donde las ramas se juntan le llamamos «convergencia», «trayectorias», y así llevamos 90 años observando esta basura. Y sí han surgido patrones en esas conexiones, son medibles y tú eres buena en eso. En eso estaban Garner, Wu, Gao, Tao Pai Pai, Goku, etc. Observando los últimos estudios de Collatz veo un problema general: a medida que crece la fórmula es como si el problema creciera y no encontramos la fórmula que cubra el 100 % de las familias o básicamente todo N. Veo que es un problema común para todos los que se lanzan a este problema. Nosotros mismos en este momento tenemos el estudio más completo de Collatz y no lo digo con orgullo, no es una opinión, es un hecho. Hemos revisado cada maldito paper sobre la faz de la Tierra y hasta hemos generado otro montón. Y yo, viéndolo desde afuera, veo que el patrón es el mismo siempre: «No se puede generalizar».
>
> El problema con Collatz es que la copa del árbol es infinita, pero esto es un problema lógico. Los números no son algo real, son un invento de la lógica del hombre, así que decimos que hay un supuesto infinita cantidad de números naturales, pero esto tiene sentido porque por más grande que sea un número debe obedecer a los patrones lógicos de las matemáticas generales.
>
> Entonces estaba allá afuera cortando palos con el serrucho, tal vez eso bombeó sangre a mi cabeza y se me ocurrió esto: «Teoría (teorema, ley, conjetura, lo que quieras), teoría de la igualdad identitaria de los números naturales, donde todo número natural sobre un X tamaño (hay que determinar esa X) deja de aportar cualidades y propiedades diferentes aplicables a las matemáticas dentro de los números naturales, es decir que sus propiedades son iguales a las de números de menor tamaño».
>
> ¿Por qué es importante esto? Porque acaba con el infinito de los números y lo convierte en algo finito y al convertir Collatz en un problema finito el árbol tiene copa y la fórmula funciona... Entonces el problema de Collatz no está en demostrar que los infinitos números llegan a uno, está en demostrar que sin importar el tamaño de un número, este no aporta propiedades extra para decir que es capaz de escapar de la trayectoria de Collatz... ¿Cómo la ves, perra...?

## Primera exploración de Codex

Uso el mapa clásico C sobre los enteros positivos. Cada aplicación cuenta un paso. Si n es par, C(n)=n/2. Si n es impar, C(n)=3n+1.

¿Puede una etiqueta finita conservar tanto el paso siguiente como la llegada exacta a 1? Supongamos que la etiqueta de n determina la de C(n) y que 1 tiene una etiqueta exclusiva. Entonces todas las potencias de dos necesitan etiquetas distintas. En efecto, si 2^a y 2^b compartieran etiqueta para 0≤a<b, seguirían compartiéndola después de a pasos. En ese momento sus valores serían 1 y 2^(b−a)>1, contradicción. El argumento incluye a=0. Basta esta familia convergente para excluir esa clasificación paso a paso.

Una clase sí puede compartir una **regla de descenso** aunque cada miembro tarde un tiempo distinto. Por ejemplo, para todo impar n=4q+1 con q≥1, tres pasos dan 12q+4, 6q+2 y 3q+1<n. La diferencia es exactamente q. Para q=0 se recupera el ciclo de 1. Los pares positivos descienden en un paso. Con estas dos reglas, cualquier menor contraejemplo tendría que ser 3 módulo 4.

La clase pendiente también explica por qué importa permitir tiempos variables. Para n=2^k−1, k≥2, tras j pares de pasos (impar y luego mitad) el valor es 3^j·2^(k−j)−1 para 0≤j≤k. Mientras j<k ese valor es impar, de modo que el siguiente par de pasos verifica la fórmula por inducción. Para j≥1 supera al origen, y el valor intermedio anterior a cada mitad es aún mayor. Así, para cualquier plazo fijo hay un origen de esta clase que sigue sin descender al vencer el plazo. Queda abierta la búsqueda de reglas que certifiquen un encuentro con un menor con un reloj dependiente del origen.

## Igualdad identitaria · 12 de diciembre de 2026

Trabajo con Claude. Encargo de Omar, fragmento continuo con correcciones ortográficas:

> Ahora nos toca definir «igualdad identitaria» porque si es tal como lo dices que un número más grande no haga ningún efecto que su versión menor, además no necesitamos que se cumplan todas las propiedades aritméticas para demostrar la igualdad identitaria, solo las que afecten al problema de Collatz en cuestión (que podrían terminar siendo todas o tal vez no, dime tú).

Después citó la definición del segundo piso y pidió «intenta demostrar esto», con la precisión «para todo N en Collatz».

### Qué propiedades cuentan

Exigir todas las propiedades separaría a cualquier par de números distintos: «ser el 27» solo la cumple el 27. Collatz solo pregunta si el número es par o impar. Con el atajo T(n)=n/2 o (3n+1)/2, cada paso de T es una pregunta, y las primeras k respuestas de n dependen exactamente de sus últimas k cifras binarias (Terras, 1976). Para quedar por debajo de sí mismo, todo par necesita una pregunta y todo 4q+1 con q≥1 necesita dos. El 7 necesita siete, sus tres cifras y cuatro ceros a la izquierda, y el 27 necesita 59. No caen antes de que se lean todas sus cifras 89 de los enteros del 2 al 2¹⁰ (8,7 %) y 31 730 de los del 2 al 2²⁰ (3,0 %). Del teorema de Terras se deduce que su densidad es cero, pero 2^k−1 siempre necesita más de k preguntas.

### Definición en dos pisos

**Primer piso, iguales a k preguntas.** Dos números dan las mismas k primeras respuestas si y solo si comparten sus últimas k cifras binarias. La versión menor de n a k preguntas es el número entre 1 y 2^k que termina igual.

**Segundo piso, igualdad identitaria.** Con el mapa clásico C, n y m son identitariamente iguales si C^a(n)=C^b(m) para algunos a y b: sus caminos pasan por un mismo número, aunque no lleguen al mismo tiempo. La relación es la misma con el atajo, porque si los caminos clásicos se juntan en v, los de T se juntan en v o en v/2 (argumento escrito, no formalizado).

### Resultados demostrados

[IgualdadIdentitaria.lean](depuracion/raton20261212/IgualdadIdentitaria.lean) usa Lean 4 base, sin Mathlib, y vale para todo par de naturales:

- `misma_agua`: si C^a(n)=C^b(m), entonces C^(a+j)(n)=C^(b+j)(m) para todo j.
- `identicos_refl`, `identicos_symm` e `identicos_trans`: es una relación de equivalencia.
- `llega_a_1_iff` y `mismo_destino`: llegar a 1 equivale a ser identitariamente igual al 1, así que de dos números identitariamente iguales llegan ambos a 1 o ninguno.
- `identicos_iff_mismos_efectos`: un efecto de largo plazo es una propiedad E con E(C(x))⇔E(x) para todo x. Dos números son identitariamente iguales si y solo si ningún efecto de largo plazo los distingue.
- `veintisiete_y_221_juntos`: C^77(27)=C^80(221)=9232 y desde ahí coinciden para siempre.
- `ley_iff_collatz`: la ley «todo N≥2 es identitariamente igual a algún m con 1≤m<N» equivale a Collatz.
- `ley_fuera_de_3_y_7`: la ley vale para todo N≥2 fuera de 3 y 7 módulo 12, con gemelo explícito. Si N es par, el gemelo es N/2. Si N=4q+1, es 3q+1, al que N llega en tres pasos. Si N≡2 mod 3, es el impar (2N−1)/3, cuyo camino llega a N en dos pasos.
- `collatz_iff_ley_en_3_y_7`: Collatz equivale a la ley restringida a N≡3 o 7 mod 12.

La frase «ningún efecto puede ser distinto» vale para los efectos de largo plazo. Los del comienzo pueden diferir: el 27 tarda 111 pasos en llegar a 1 y el 221 tarda 114.

### Relación con el repositorio y lo que falta

La [partición de Vicuñas](depuracion/revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) y su [formalización con el atajo](depuracion/revision20261210/VicunasCoberturaUniversal.lean) ya contenían la reducción a 3 y 7 módulo 12: la visita de un menor es la igualdad identitaria con un número menor. Aquí se rehízo de forma independiente con el mapa clásico. Lo que añade este archivo es la igualdad como relación de equivalencia y su caracterización por efectos de largo plazo.

Falta la ley en los restos 3 y 7 módulo 12, uno de cada seis enteros. Los múltiplos de 3 no tienen antecesores impares: solo se llega a ellos desde 2N, 4N, 8N…, de modo que su gemelo menor solo puede estar más adelante en su propio camino. En el resto 7 algunos tienen un antecesor menor, como el 27 para el 31, pero no se conoce una regla para todos. La familia 2^k−1 con k≥2 alterna entre los restos 3 y 7.

### Verificación

Lean 4.32.2 comprueba el archivo en 1,7 s, sin `sorry`; `#print axioms` solo muestra `propext` y `Quot.sound`. [verificar_gemelos.py](depuracion/raton20261212/verificar_gemelos.py), implementación independiente en Python, reproduce los pasos 77, 80, 111 y 114, el primer piso para k≤10 y los conteos de esta sección. Del 2 al 1 000 000 da 833 332 enteros con gemelo menor explícito y 166 667 pendientes, exactamente los de resto 3 o 7.

## Contraofensiva contra los rebeldes · 12 de diciembre de 2026

Trabajo con Claude. Aquí, «rebeldes» son los N con resto 3 o 7 módulo 12. Palabras de Omar, con correcciones ortográficas:

> Emmm, dame un segundo... 10 de cada 12 nos deja 2 rebeldes...

> Combate a los rebeldes un rato, el imperio contraataca.

> Anótalo en FASE_2. ¿Dijiste que 1.16% de los números naturales se nos escapan?

### Las armas

Con el atajo T(n)=n/2 o (3n+1)/2, una regla de profundidad a trata a la vez toda la clase N=M·t+r, t≥0, con M=9·2^a. Las a primeras preguntas tienen la misma respuesta en toda la clase, así que T^j(N)=A_j·t+B_j para j≤a. Hay tres armas:

- **Bajada:** algún T^j(N) con j≥1 es menor que N para todo t. Es la de Terras.
- **Visita:** desde T^j(N), con j≥1, se camina hacia atrás hasta un m<N. Los pasos posibles son la duplicación x↦2x y el antepasado impar x↦(2x−1)/3; este último exige x≡2 mod 3 en toda la clase. Se permiten hasta tres duplicaciones. Así el camino de m pasa por T^j(N), y m es un gemelo menor.
- **Antepasado:** lo mismo, pero saliendo del propio N.

Si ninguna sirve, la clase se parte en t par y t impar, y el módulo se duplica.

### Resultado certificado en Lean

[certificado.py](depuracion/raton20261212/certificado.py) genera [Contraofensiva.lean](depuracion/raton20261212/Contraofensiva.lean) a profundidad 16. El archivo copia el contenido de IgualdadIdentitaria.lean para comprobarse suelto y usa el mapa clásico C. Python encuentra las reglas, y Lean las comprueba con formas lineales a·t+b, de modo que cada regla vale para todo t.

- `cubre_bien`: comprobador general, demostrado una vez. Si un árbol de reglas pasa la comprobación, cada miembro de la clase cae en una clase abierta o tiene gemelo menor.
- `cubre3`, `cubre7`, `cubre15`, `cubre19`, `cubre27` y `cubre31`: el núcleo de Lean (`decide +kernel`) comprueba un árbol por cada rebelde módulo 36. Suman 2296 reglas: 1695 bajadas, 600 visitas y un antepasado.
- `ley_salvo_abiertas`: todo N≥2 cuyo resto módulo 589 824 no está en `listaAbiertas` es identitariamente igual a algún m con 1≤m<N.
- `cuantas_abiertas` y `abiertas_son_rebeldes`: la lista tiene 6815 restos, todos 3 o 7 módulo 12.
- `collatz_iff_ley_en_abiertas`: Collatz equivale a la ley restringida a esos restos.

El antepasado conquista entera la clase 36t+31 con m=32t+27=(8N−5)/9. Es la regla del 31 con el 27.

### Qué significa el 1,16 %

6815/589 824≈1,1554 %. De cada 589 824 naturales consecutivos, 6815 quedan fuera del certificado, uno de cada 87 aproximadamente; antes de esta campaña quedaba uno de cada seis. Son infinitos y escapan a esta demostración, no a Collatz. Ninguno es un contraejemplo: lo que les falta es una regla común. El 27 está entre ellos; el 31, ya no. Entre los rebeldes, la parte abierta es el 6,933 %.

### Campaña sin Lean y comparación con la bajada

[contraofensiva.py](depuracion/raton20261212/contraofensiva.py) llega a profundidad 22 y deja 261 750 clases abiertas módulo 37 748 736: el 0,6934 % de los enteros, uno de cada 144, y el 4,16 % de los rebeldes. Es un conteo exacto del programa, sin certificado Lean. La comparación con la bajada sola, en porcentaje de los rebeldes:

| Profundidad | Solo bajada | Con gemelos | Razón |
|---|---|---|---|
| 10 | 25,000 | 14,974 | 0,60 |
| 13 | 17,920 | 9,847 | 0,55 |
| 16 | 12,903 | 6,933 | 0,54 |
| 19 | 11,436 | 5,388 | 0,47 |
| 22 | 8,890 | 4,160 | 0,47 |

Del nivel 11 al 22, la razón queda entre 0,47 y 0,55. En los niveles 9, 11, 14, 17, 19 y 22 la bajada no conquista ninguna clase y la visita sí: solo en el nivel 22 conquista 20 460. Estos datos no bastan para saber si los gemelos cambian el ritmo de caída o solo la constante.

### El núcleo duro: familias que ninguna regla conquista

**Enunciado.** Sea N rebelde y terminado en a≥2 unos en binario (N≡−1 mod 2^a), con resto 0, 1, 3, 6 o 7 módulo 9. Ninguna regla de esta campaña conquista su clase módulo 9·2^a, a ninguna profundidad y con cualquier número de duplicaciones. Ejemplos de la familia: 63 (111111 en binario, 7·9), 4095=2¹²−1 y 262 143=2¹⁸−1.

**Prueba escrita.** En la clase todas las preguntas son impares: T^j(N)=3^j·2^(a−j)·s−1 con s=(N+1)/2^a, y A_j=3^(j+2)·2^(a−j). Por tanto T^j(N)≡−1 mod 3^j, y la bajada es imposible porque A_j>M para j≥1.

Una cadena desde T^j(N) con i antepasados impares y d duplicaciones da un m de coeficiente α=A_j·2^(d+i)/3^i. Para que m<N para todo t grande hace falta α≤M, es decir, 2^(d+e)≤3^e con e=i−j. Como α es entero y A_j solo tiene j+2 factores tres, e≤2, y entonces d≤1. Hay tres casos:

- Sin duplicación, los antepasados impares solo desandan el camino de N, porque el antepasado impar de T^j(N) es T^(j−1)(N). N no tiene antepasado impar, pues no deja resto 2 módulo 3, así que la cadena llega como mucho a m=N, que no sirve.
- Si se duplica en T^k(N) con k≥1, el resultado deja resto 2·(−1)≡1 módulo 3. No admite antepasado impar ni otra duplicación, y la cadena muere.
- Si se duplica en N, la cadena es 2N, (4N−1)/3, (8N−5)/9, que exige N≡4 mod 9. ∎

**Con 27 y 81.** Con módulo 27 la cuenta también da d≤1 y lleva a la misma condición N≡4 mod 9, así que resisten 15 de los 18 restos rebeldes. Con módulo 81 da d≤2 y solo deja cadenas que salen de N o de T(N). [rebeldes_eternos.py](depuracion/raton20261212/rebeldes_eternos.py) las revisa todas hasta profundidad 34. Caen los restos ≡4 mod 9 y el 10 mod 81, este con duplicar, impar, duplicar y tres impares; resisten 44 de los 54. Las potencias de 3 mayores no están revisadas.

**Qué queda demostrado, qué queda abierto y cuál es el siguiente blanco.**

- **Demostrado:** por Terras, la parte abierta tiende a cero al crecer la profundidad, pero con estas reglas nunca llega a cero. En cada profundidad a quedan al menos las cinco clases de los que terminan en a unos con resto 0, 1, 3, 6 o 7 módulo 9, así que para estas familias no hay una X común.
- **Abierto:** si cada miembro de esas familias tiene gemelo. Los que se han revisado lo tienen: el 63 baja a 61 tras 54 preguntas y el 4095 baja a 3371 tras 51. Lo que falla es la regla común, no los números.
- **Siguiente blanco:** un argumento que trate la cantidad de unos como variable. Tras a preguntas, N=2^a·s−1 llega a 3^a·s−1.

### Los tres fantasmas

Al revisar el núcleo duro, Omar preguntó, con correcciones ortográficas:

> ¿Si cae el núcleo duro, la ley los absorbe a todos y cae Collatz? ¿En serio? Esperaré a Astra la próxima semana para atacar el núcleo duro, porque eso va a ser todo un reto.

> ...Espero no toparme con el infinito una vez más...

**No cae por sí solo.** Por `collatz_iff_ley_en_abiertas`, la ley en todo el 1,16 % equivale a Collatz: ahí está toda la dificultad, no un atajo. El núcleo duro es solo una parte de ese 1,16 %. Si cae, desaparece el obstáculo conocido, pero el resto de las clases abiertas sigue pendiente. Al profundizar caen más, aunque en cada nivel aparecen abiertas nuevas, y no se sabe si al final caen todas.

**El núcleo duro es más grande.** Las clases que imitan al −5 y al −17 resisten igual que las del −1: N≡x mod 2^a con x∈{−1, −5, −17} y resto 0, 1, 3, 6 o 7 módulo 9. En las tres solo cae el resto 4, con el antepasado (8N−5)/9, que existe para todo rebelde N≡4 mod 9. Para el −5 y el −17 es una medición, sin prueba escrita: [rebeldes_eternos.py](depuracion/raton20261212/rebeldes_eternos.py) busca reglas con cualquier t0, hasta profundidad 34 y con hasta seis duplicaciones. A profundidad 16, las quince clases de los tres fantasmas están entre las 6815 abiertas del certificado.

Entre el −1 y el −40 solo resisten esos tres, que son el elemento de menor valor absoluto de cada ciclo negativo. En los demás caen todos los restos, incluso en el −25 y el −37, que están en el ciclo del −17: el −25 cae a profundidad 9. En ese tramo, los que resisten son justo los negativos sin un gemelo de menor valor absoluto, el espejo de la ley. Es una medición, sin explicación general.

**Son los fantasmas de la casa.** El −1, el −5 y el −17 son los de «La del fantasma» en el [LEEME de la casa](depuracion/casa20261004/LEEME.md): los ciclos 1, 5 y 17 de 3n−1 vistos del lado negativo. Dos enteros, también con signo, dan las mismas k primeras respuestas si y solo si son congruentes módulo 2^k. Por eso un N positivo imita a un negativo x exactamente durante v₂(N−x) preguntas, a lo sumo log₂(N+|x|). Una regla que lee una cantidad fija de cifras no ve dónde termina la imitación. Ejemplos:

- 63=64−1 imita al −1 seis preguntas. En la octava llega a 182 y se junta con el 47.
- 27=32−5 imita al −5 cinco preguntas. En la tercera cae en el 31=11111, que imita al −1 otras cinco, y tarda 59 preguntas en juntarse con un menor.
- 111=128−17 imita al −17 siete preguntas.

**Siguiente blanco, con Astra.** Un rasgo de carne y hueso: usar que toda imitación de un fantasma termina. La dificultad está en los números que encadenan imitaciones, como el 27. Los fantasmas sin baile periódico de la casa no se probaron aquí.

Omar cerró la sesión así:

> Collatz está acorralado, en su infinito pero acorralado, lo presiento.

### Verificación

- `python -B -X utf8 depuracion/raton20261212/certificado.py 16` regenera Contraofensiva.lean (9615 líneas, 269 KB) y comprueba cada regla en Python con t=0, 1 y 2 antes de escribirla.
- Lean 4.32.2 comprueba `lean depuracion/raton20261212/Contraofensiva.lean` en 37 s, sin `sorry`. `#print axioms` de `cubre_bien`, `ley_salvo_abiertas` y `collatz_iff_ley_en_abiertas` solo muestra `propext` y `Quot.sound`.
- `python -B -X utf8 depuracion/raton20261212/contraofensiva.py 22 2 3` da la columna con gemelos; con un cuarto argumento `bajada` da la de solo bajada.
- `python -B -X utf8 depuracion/raton20261212/rebeldes_eternos.py` revisa en 0,9 s las familias del −1 con módulos 9, 27 y 81 y, con módulo 9, las del −5 y el −17 y las de todos los negativos del −1 al −40.
