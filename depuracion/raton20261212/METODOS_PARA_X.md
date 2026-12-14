# Qué métodos sirven para buscar la base X

12 de diciembre de 2026 · [La pregunta de Omar](MENSAJES_DE_OMAR.md#la-duda-sobre-la-equivalencia) · [La copa y las uves](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves)

**Recomendación.** Buscar una regla para el mínimo de cada componente. Una V puede recibir a dos números grandes sin acercar al origen a un representante menor. En cambio, si una regla construye un gemelo menor para cada positivo fuera de una base B, todos los mínimos están en B. Queda demostrar la llegada a 1 dentro de B. Hay un [antecedente publicado](https://nntdm.net/volume-31-2025/number-3/471-480/) que llama a la primera propiedad *suficiencia recursiva*.

En esta nota los orígenes son enteros positivos. T divide por 2 al par y envía al impar a (3n+1)/2. Cada paso cuenta una pregunta. Dos orígenes comparten identidad si Tⁱ(n)=Tʲ(m) para algunos i,j≥0. Es la misma relación que para el mapa clásico C. Cada paso abreviado sigue una o dos flechas de C, y si se omite un encuentro clásico en un par y, ambos recorridos abreviados pasan por y/2. Pueden cambiar los relojes y los lugares de primera reunión. Los negativos se usan sólo como referencias algebraicas.

## Qué aporta cada método

| Método y fuente | Qué permite exigir | Límite para X |
|---|---|---|
| [Monks, teorema 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) | Cada órbita se reúne con la de algún miembro de cualquier progresión aritmética positiva infinita de paso positivo. | El representante puede ser mayor. Ya se estudió una [construcción local](../revision20261210/UNA_PROGRESION_SUFICIENTE.md). |
| [Ansari, definición 1.3 y teorema 2.1](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf) | Si cada n>1 exterior a F comparte futuro con un positivo menor, para verificar hasta N basta verificar F hasta N. | Un conjunto infinito de referencia aún necesita una prueba interna. Adoptamos B=F∪{1}. La [objeción al lema 3.1](https://rstation.ai/r/collatz/posts/50) afecta a una criba posterior, que aquí no se usa. |
| [Monks, Monks, Monks y Monks, teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) | Toda fuga y todo ciclo positivo no trivial pasan por 20 módulo 27. Se puede investigar una sola familia de paso obligado. | Visitar esa familia puede costar un aumento de tamaño. Hay que controlar el regreso. |
| [Weaver, preprint 213, v1](https://rstation.ai/problems/collatz/papers/213) | Al imponer un techo H a los valores de T y conservar las aristas con ambos extremos bajo el techo, la primera altura que conecta n con un menor es el menor pico de dos caminos que se reúnen. | Un múltiplo fijo de n como techo deja casos fuera. Este método permite medir cuánto hay que subir para acreditar una V útil. |
| [Wren, preprint 64, v3](https://rstation.ai/problems/collatz/papers/64) | El autor demuestra que un conjunto de positivos invariante en ambas direcciones de T y reconocido por un autómata finito en base 2 o 3 es vacío o total. | Si se aplica a la cuenca de 1, demostrar que un autómata la reconoce ya sería tan fuerte como Collatz. Es distinto reconocer cuándo se puede aplicar una regla local. |

La [formalización de la base](IgualdadIdentitaria.lean) deduce el criterio de forma independiente. Sirve también para bases que contienen infinitas familias. El antecedente de Ansari impide atribuir novedad al mero criterio. Las referencias de rStation se usan como preprints, sin dar por auditados íntegramente sus cálculos.

## Una comprobación del paso obligado

El argumento siguiente permite usar el resultado del módulo 27 sin depender de la enumeración abreviada de la figura 6.3 del [texto de arXiv](https://arxiv.org/pdf/1204.3904#page=23).

Supongamos que una órbita positiva evita 20 módulo 27. Tras las divisiones iniciales y el primer paso impar es coprima con 3 y sigue siéndolo. Un 13 conduciría a 20 por cualquiera de las dos paridades. Desde 26, un paso par lleva a 13 y uno impar permite repetir 26. Esa repetición termina porque cada paso impar reduce en uno v₂(x+1). Así se excluyen 26 y 13. Aquí se usa precisamente que toda imitación de −1 por un positivo termina.

Sin 20, el 10 carece de entrada, el 5 sólo recibe del 10 y el 16 sólo del 5. Al cabo de tres pasos más se descartan los tres. En los doce residuos restantes, dos impares seguidos obligan a dos pares. El texto de arXiv enumera los comienzos 1 y 19. El [cotejo del grafo](cotejar_metodos.py) encuentra también 7 y 25.

```text
 1 →  2 → 17 → 22 → 11
19 →  2 → 17 → 22 → 11
 7 → 11 → 17 → 22 → 11
25 → 11 → 17 → 22 → 11
```

Desde cualquier posición de esa cola se puede leer uno de tres bloques. Un paso par da x/2. Un impar y un par dan (3x+1)/4. Dos impares y dos pares dan (9x+5)/16. Los tres resultados son menores que x si x>1. Por descenso, toda órbita que evita 20 módulo 27 llega a 1. Así se conserva la conclusión del teorema.

**Una manera de usarlo para X.** Sea P={20+27t con t≥0}. En cualquier componente ajena a 1 habría un elemento mínimo entre sus miembros de P. Conviene buscar para cada p de P una reunión con 1 o con otro miembro de P estrictamente menor. La llegada de un menor cualquiera a p ya está garantizada por (2p−1)/3. Por ejemplo, 13 llega a 20 y queda fuera de P. Usar ese menor sin controlar su retorno a P dejaría intacta la dificultad.

## Qué dicen los trabajos sobre los fantasmas

Sea H(n) el primer índice i≥0 desde n en que algún 1≤m<n alcanza Tⁱ(n), con cualquier reloj j≥0 desde m. Si no existe, H(n)=∞. Las cotas siguientes son de densidad natural relativa dentro de cada clase binaria especificada, primero a longitud fija.

- [Weaver, preprint 178, §7, teoremas 4 y 5](https://rstation.ai/problems/collatz/papers/178) obtiene para t pasos impares iniciales una fracción límite superior a 0,5102 con H>t. En las clases de r≥1 vueltas de −5 y hasta dos impares adicionales, al menos 0,17786 sobrevive hasta el final del prefijo.
- [Lean Assurance Lab, preprint 339, §1, 12 de diciembre](https://rstation.ai/problems/collatz/papers/339) da una fracción superior a 1/3 con H>11r al prescribir r≥1 repeticiones de 11110111000, la vuelta de −17. El trabajo también estudia continuaciones concretas. Su nombre de autor no constituye una certificación en Lean.
- [Weaver, preprint 21, §§3 y 6](https://rstation.ai/problems/collatz/papers/21) combina vueltas de ciclos negativos diferentes y calibra la salida para obtener un visitante menor. El laboratorio ya trató una [salida de −5](../revision20261210/SALIDAS_DEL_CICLO.md) con igualdad de contadores.

Esto explica por qué importa mirar **después** de la imitación y permitir relojes diferentes. Ninguna de estas fracciones es la de una de las quince clases con residuo ternario fijado. Tampoco excluyen un encuentro posterior.

## Ensayo en las quince clases del Ratón

Combinamos la salida de una referencia con un origen menor que imita a −1. El número de vueltas es variable. No se afirma prioridad sobre estas identidades. Medimos la fracción exacta que certifica esta regla concreta dentro de cada resto original.

Fijar g en {1,5,17} y ρ en {0,1,3,6,7}. La clase original es n≡−g módulo 2¹⁶ y n≡ρ módulo 9. Son quince de los 6815 restos abiertos. Escribir n=2ᵃq−g con q positivo impar y a≥16. Para cada fila tomar a=Lr, donde r es un entero y L la longitud de la vuelta. Las condiciones sobre q están en la tabla. Los relojes i y j son de T y certifican Tⁱ(n)=Tʲ(m).

| Referencia | a y r | Condición | Menor m | (i, j) | Fracción de cada clase |
|---|---|---|---|---|---|
| −1 | a=r, r≥16 | 3^(r−1)q≡3 mod 4 | 2^(r−1)q−1 | (r+2, r+1) | 1/2 |
| −5 | a=3r, r≥6 | 9ʳq≡21 mod 32 | 2^(2r)q−1 | (3r+5, 2r+5) | 1/112 |
| −17 | a=11r, r≥2 | 2187ʳq≡81 mod 128 | 2^(7r)q−1 | (11r+7, 7r+7) | 1/8188 |

**Prueba de las reuniones.** Una vuelta de −1, −5 y −17 usa respectivamente (L,p)=(1,1),(3,2),(11,7), con p pasos impares. Por sustitución en T, el bloque lleva 2ᴸs−g a 3ᵖs−g. Las tres palabras son 1, 110 y 11110111000. Repetir r veces da 3^(pr)q−g. En las tres filas m es positivo y menor que n porque la diferencia entre las potencias de dos de ambos orígenes, incluso con q=1 y el primer r admisible, supera g−1 y crece con r.

Para −1 escribir z=3^(r−1)q=4t+3. Tras r y r−1 pasos se llega a 3z−1 y z−1. Dos pasos más dan en ambos casos 3t+2.

Para −5 y −17 sea 2ʷ=g−1, con w=2 o 4. Tras Lr y pr pasos se llega a y=3^(pr)q−g y a y+2ʷ. La condición de la tabla equivale a y=2^(w+2)u con u impar. Después de w mitades quedan 4u y 4u+1. En tres pasos ambos dan (3u+1)/2. Se acredita un encuentro, sin exigir que sea el primero.

**Prueba de las fracciones.** Para cada r la condición selecciona un único q módulo 2ᵇ, con b=2,5,7 respectivamente, pues el coeficiente de q es impar. El residuo es impar y fija v₂(n+g)=Lr. El residuo ρ fija independientemente q módulo 9. Por el teorema chino del resto queda una progresión de módulo 9·2^(Lr+b), de peso 2^(16−Lr−b) en la clase original. Distintos r dan conjuntos disjuntos. La cola desde R está contenida en 2^(LR) | n+g y tiene densidad relativa a lo sumo 2^(16−LR). Se pueden sumar los pesos sin asumir independencia entre vueltas. Desde r₀=techo(16/L), la suma es 2^(16−Lr₀−b)/(1−2^(−L)).

**Alcance.** Cada clase tiene infinitos aciertos e infinitos orígenes que esta regla deja sin decidir. El avance se mide dentro de las quince clases, sin extrapolarlo al 1,16 % ni cambiar el certificado original.

## Qué probar en la siguiente sesión

1. **Repetir el ensayo en todas las fases de −17.** Tras a=11r+j preguntas queda y=3ᵖq−h, donde p cuenta los impares del prefijo completo y −h es la fase final. El candidato 2ᵖq−1 llega a y+h−1. Para cada fase buscar palabras cortas que reúnan esos dos valores. Medir la unión disjunta de clases y guardar una salida que resista todas las palabras probadas. Es la primera opción porque la fila de −17 sólo usa a múltiplo de once.
2. **Controlar el mínimo dentro de P.** Probar si, en las salidas que resistan, cambiar de representante permite disminuir el índice t de 20+27t. Una vuelta al mismo representante no acredita progreso. En caso de fallo, identificar qué condiciones de fase y residuo lo permiten.
3. **Usar 3x−1 como control.** Tiene ciclos distintos por 1, 5 y 17. Una regla local que conectase esas tres identidades al cambiar el signo contendría un error. Para cada regla anotar dónde interviene el signo del aditivo.

## Comprobaciones reproducibles

Desde la raíz del repositorio, con Lean 4.32.2 y Python 3.

```sh
lean depuracion/raton20261212/IgualdadIdentitaria.lean
lean depuracion/raton20261212/Salidas.lean
python3 -B depuracion/raton20261212/cotejar_metodos.py --vueltas 32 --muestras 10
```

[Salidas.lean](Salidas.lean) certifica las vueltas, su repetición y las tres igualdades de extremos para parámetros arbitrarios sujetos a las ecuaciones indicadas. En la primera fila la variable de Lean es r−1. Los tres teoremas finales usan propext, Classical.choice y Quot.sound, sin sorryAx. La positividad, el orden, la cuenta relativa, el argumento módulo 27 y la interpretación para C son pruebas escritas. Python comprueba el grafo y 4800 parejas por iteración directa, incluidas las primeras vueltas admisibles. El conjunto de restos se contrastó con el siguiente cálculo en el certificado generado, sin modificarlo.

```sh
{
    cat depuracion/raton20261212/Contraofensiva.lean
    echo 'open IgualdadIdentitaria'
    echo '#eval listaAbiertas.filter (fun r => (r % 65536 == 65535 || r % 65536 == 65531 || r % 65536 == 65519))'
} | lean --stdin
```
