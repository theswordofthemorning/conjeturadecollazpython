# Un mapa finito de todos los positivos

[Pregunta de Omar](MENSAJES_DE_OMAR.md#familias-que-cubren-todo-n) · [Cálculo y generador](mapa_familias.py) · [Las 96 filas](evidencia_mapa_familias.txt) · [Verificador Lean](MapaFamilias.lean)

Tomamos 96 familias infinitas. El número de cada familia es su primer miembro. Para k=0,1,2,… se escribe

    Fᵣ(k) = r + 96k,    1 ≤ r ≤ 96.

La 27 empieza por 27, 123, 219, 315. La 96 contiene 96, 192, 288, … Cada positivo n ocupa una única posición. Al dividir n−1 por 96, el cociente da k y el resto más uno da r. Si se incluye el cero en ℕ, se añade la clase separada {0}. Es un punto fijo fuera de la conjetura positiva.

Usamos el atajo T(n)=n/2 en pares y (3n+1)/2 en impares. Escribimos n∼m cuando hay i,j≥0 tales que Tⁱ(n)=Tʲ(m). Desde ese sitio comparten futuro. Es la misma relación que con el mapa clásico, pues el atajo junta una salida impar con la división obligatoria que sigue y cualquier reunión omitida continúa hasta el siguiente valor impar o el ciclo del 1.

## Tres preguntas diferentes

**¿Cubre el mapa todo número?** Sí, por la división anterior. Elegimos 96=32·3 para conservar cinco paridades y una condición módulo tres. Son las cifras usadas por la [base X](TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base).

**¿Qué familias ya dan un menor?** Para cada n>1 se toma la primera fila que corresponda. Todas las condiciones dependen de r. Cada reloj cuenta pasos de T, primero desde n y luego desde m.

| Condición en orden | Familias nuevas | Menor m | Relojes (i,j) |
|---|---:|---|---|
| n par | 48 | n/2 | (1,0) |
| n≡1 mod 4 | 24 | (3n+1)/4 | (2,0) |
| n≡3 mod 16 | 6 | (9n+5)/16 | (4,0) |
| n=32v+23 | 3 | 16v+11 | (5,4) |
| n≡2 mod 3 | 5 | (2n−1)/3 | (0,1) |
| Base X | 10 | Falta una regla general | Abiertos |

La cuarta fila se reúne en 27v+20. En la quinta el menor llega al propio n. Las diez familias restantes son **7, 15, 27, 31, 39, 43, 63, 75, 79 y 91**. Estas reducciones pueden cambiar de familia. El 1 es la raíz. Cada reducción estricta permite continuar por inducción. La [formalización previa](ReduccionTres.lean) cubre la reducción a X.

**¿Y si buscamos la igualdad dentro de cada familia?** Basta conseguirla dentro de una sola, elegida de antemano. Para cada r entre 1 y 96 las tres afirmaciones siguientes son equivalentes.

1. Todo entero positivo llega a 1.
2. Para todo k≥0 se tiene Fᵣ(k)∼r.
3. Para todo k≥0 se tiene Fᵣ(k+1)∼Fᵣ(k).

Si todos llegan a 1, todo par tiene un sitio común. Desde la tercera afirmación, la transitividad da la segunda por inducción en k. Para pasar de la segunda a la primera usamos el mapa de llegadas que sigue. Que una progresión aritmética cualquiera sea suficiente tiene un [antecedente de Monks recogido en el laboratorio](../revision20261210/UNA_PROGRESION_SUFICIENTE.md). Aquí se cuantifica la llegada simultánea al mismo sitio y se comprueba el criterio para el mapa elegido.

## Los 96 visitantes de un mismo sitio

Dado n>0, sea y el primer sitio de su trayectoria que no es múltiplo de tres. Puede ser el propio n. Si es múltiplo de tres, se divide hasta un impar y su siguiente salida da una unidad módulo tres. Para **cada** r existe un índice k y un j entre 0 y 35 con Tʲ(Fᵣ(k))=y. El origen y el sitio y son los mismos en las 96 elecciones. Los j y los k pueden cambiar.

Así, al suponer la segunda afirmación, n∼Fᵣ(k)∼r. Los primeros 96 miembros r alcanzan el 1, como comprueba Lean en los pasos 73 o 74 del atajo. Luego n también lo alcanza. El resultado garantiza un visitante de cada familia, sin exigir que sea menor. Por ejemplo, desde 27 se llega en un paso al 41. El visitante 3271 de la familia 7 llega al 41 en 19 pasos.

### Certificado de la cota superior

Sea Sⱼ la cantidad de entradas impares en los primeros j pasos. El [lema de traslación](TresUnos.lean) da Tʲ(m+2ʲa)=Tʲ(m)+3^Sⱼ(m) a. Cada hoja propone un miembro m=Fᵣ(k) que alcanza y₀ en j≥5 pasos con Sⱼ(m)=d−1. Para todo t≥0,

    Tʲ(m + 3·2ʲt) = y₀ + 3ᵈt.

El nuevo origen sigue en la misma familia porque 96 divide 3·2ʲ. Se parte de las clases 1 y 2 módulo tres. Una clase y₀ módulo 3ᵈ se certifica o se divide en sus tres hijos y₀+i·3ᵈ módulo 3^(d+1), i=0,1,2. Las 46 710 hojas, sumando las 96 tablas, dan cobertura completa a cualquier altura numérica.

Para encontrar las hojas se comienza con T⁵(Fᵣ(k))=p+qk, donde p=T⁵(r) y q=3^(1+S₅(r)). Para r=96 se usa T⁶(96+192k)=5+9k. Desde y₀ se retrocede por bloques de duplicaciones y una inversión impar cuando sea entera, buscando un sitio congruente con p módulo q. Tras t pasos inversos con l impares, la diferencia inicial q·3ˡ entre destinos da una diferencia 2ᵗq en esos sitios. Para una inversión impar adicional se fija otra cifra del destino. El verificador sólo necesita los testigos finales y las tres ramas de cada nodo.

### Por qué 34 no bastan

El plazo 35 es óptimo para alcanzar un y arbitrario fijado de antemano y coprimo con tres, permitiendo elegir un origen en cada familia. Por ejemplo y=7066555 exige 35 pasos desde la familia 95. Un visitante es 16921496351. El [control](mapa_familias.py) comprueba el mínimo por niveles completos desde y, admitiendo todos los caminos y también los encuentros en menos de cinco pasos. Desde cada w las entradas son 2w y, si w≡2 mod 3, (2w−1)/3. Se incluyen otros testigos de necesidad para las 96 filas. Para la familia 27 el óptimo es 28. Estas cifras se refieren al sitio fijado, no a la primera reunión en cualquier punto de la órbita.

## Una subfamilia con igualdad interna en cada fila

Tomar vecinos Fᵣ(k), Fᵣ(k+1). Tras cinco pasos están en p+3ᵍk y p+3ᵍ(k+1), donde p=T⁵(r), g=1+S₅(r) y 1≤g≤6. Esto incluye r=96 con p=3 y g=1. En cada fila de la tabla se comprueban Tʰ(w)=Tʰ(w+3ᵍ) y Sₕ(w)=Sₕ(w+3ᵍ).

| g | Distancia 3ᵍ | h | w |
|---:|---:|---:|---:|
| 1 | 3 | 6 | 10 |
| 2 | 9 | 7 | 104 |
| 3 | 27 | 9 | 426 |
| 4 | 81 | 12 | 1232 |
| 5 | 243 | 13 | 2384 |
| 6 | 729 | 15 | 17066 |

Se elige k₀ entre 0 y 2ʰ−1 tal que p+3ᵍk₀≡w módulo 2ʰ. Existe y es único por ser 3ᵍ impar. La traslación conserva el encuentro para todo k=k₀+2ʰt, t≥0. En la familia 27 se obtiene k₀=3347 y

    T¹⁸(321339 + 786432t) = T¹⁸(321435 + 786432t) = 8045 + 19683t.

Se han certificado infinitos enlaces consecutivos en cada familia. Para demostrar la tercera afirmación haría falta cubrir **todos los índices** de una misma familia. El índice t de esta construcción recorre una subfamilia y deja otros índices pendientes.

## Usar cualquier menor de la misma fila

Con un [menor a reloj libre](VENTANA_FAMILIAS.md) se puede calcular el orden de la cantidad pendiente tras h pasos del mayor y demostrar una ventana común de encuentros en las 96 filas. Si el mayor llega al 1, [68 pasos del menor](RELOJ_MENOR.md) bastan siempre y son óptimos en conjunto. Se reduce la cuestión a conectar una [lista infinita de proporción cero](LISTA_FAMILIAS.md) en una sola de las familias.

## Subfamilias con dos relojes diferentes

En [cada una de las 96 filas](INICIO_TERNARIO.md#un-enlace-afín-por-fila) hay una progresión de mayores y una de menores que se unen en hasta seis y diecisiete pasos, respectivamente. Los parámetros están verificados en Lean. En la fila 27 se pueden tomar 190299+209952t y 178203+196608t con relojes 1 y 12. También hay [esperas largas con fórmula explícita](FAMILIAS_EXPLICITAS.md) para cualquier presupuesto J≥5 del menor.

## Reproducción

Desde esta carpeta, con Lean 4.32.2 sin Mathlib. El archivo grande de árboles se regenera en un directorio temporal. El cálculo de mínimos y la tabla de vecinos se comprueban en Python con enteros. Lean comprueba la partición, la cobertura en 35 y la equivalencia con las igualdades entre vecinos.

```sh
dir=$(mktemp -d)
export LEAN_PATH="$dir"
lean --version
for modulo in Salidas PuenteFases Copa TresUnos CoberturaTres LimitesTres ReduccionTres MapaFamilias
do
    lean -o "$dir/$modulo.olean" "$modulo.lean" || exit 1
done
python3 -B mapa_familias.py --lean "$dir/Tabla96.lean" --datos "$dir/filas.json" > "$dir/mapa.txt"
cmp "$dir/mapa.txt" evidencia_mapa_familias.txt
lean "$dir/Tabla96.lean"
```

Las columnas de la [evidencia](evidencia_mapa_familias.txt) dan r, tipo de reducción, plazo óptimo para un destino unitario, destino extremo, visitante que alcanza el plazo, número de hojas, índice k₀ de la pareja, pasos totales, sitio común y peso de cada vecino.
