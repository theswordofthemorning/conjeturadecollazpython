# Ratón, Leonas, Cigarras y Vicuñas · Cuatro intermediarios

17 de diciembre de 2026 · C255, B246 y A245 · [Por qué estudiar 27 759](MINIMO_DESTINO.md#los-1780-y-el-contraste-posterior)

## C255 · ¿Puede ser indispensable un lado menor sin elegir?

Sí. Se fija la [red de lados](MINIMO_DESTINO.md#c254--tres-formas-de-justificar-el-destino). Cada arista cuesta un enlace y exige una hoja terminal común. Buscamos el menor número de enlaces desde un elegido derecho A hasta **cualquier** elegido de código inferior. Las fechas se miden en pasos de T desde cada origen, contando la fecha cero. Hay dos reglas de ampliación. En la primera sólo A avanza desde 15. En la segunda avanzan todos.

**Resultado.** En toda la familia siguiente, A sigue aislado a plazo 18 con ambas reglas. A plazo 19 necesita cinco enlaces si sólo avanza él. Todos los caminos mínimos pasan por B,C,D,E en ese orden. C tiene código menor que A pero no es elegido. Si se amplían todos, la distancia es cuatro y se puede omitir C. La prueba combina argumentos escritos con cálculos finitos exactos.

Sea t≥0 entero, M=2^94·3^13, u=Mt. Los nombres de la tabla designan lados. El código se calcula con el índice de la fila, incluso cuando t es positivo.

| Lado | Índice | Código en t=0 | Origen | Fecha desde el origen de A |
|---|---|---:|---|---:|
| A | 13879+u | 27759 | derecho | 0 |
| B | 15827+3^14 u/2^22 | 31655 | derecho | 22 |
| C | 13354+3^17 u/2^27 | 26709 | derecho | 27 |
| D | 16043+3^26 u/2^41 | 32087 | derecho | 41 |
| E | 14455+3^36 u/2^57 | 28911 | derecho | 57 |
| U | 3477+9·3^51 u/2^86 | 6954 | izquierdo | 86 |

Usar cualquier L entero con índice de D < L ≤ 16384+7u/6. En orden de código U<C<A<E<B<D. Sólo C queda fuera de los [elegidos](INDUCCION_IMPARES.md). Las cinco visitas son igualdades ordinarias desde 1124219+81u, con 14, 17, 26, 36 y 51 pasos impares previos. El origen de U es menor también como entero. Para t=0 tarda otros 58 pasos en llegar a 1. Para t>0 sólo se deduce aquí el descenso. [Lean verifica orden y visitas](CuatroIntermedios.lean).

## B246 · Todas las puertas de los cuatro primeros lados

Una hoja se nombra por su valor en t=0. Su valor general es afín en t. Se conservan todas las comparaciones de la tabla.

| Lado | Hojas en 0…15 | Nuevas en 16…19 |
|---|---|---|
| A | 337647, 749479, 1067131, 1200523, 1264747 | 427335, sólo en 19 |
| B | 342255, 427335, 540847 | 866335 |
| C | 342255, 540847, 866335 | 462567 |
| D | 462567, 780583, 866335 | 493963 |
| E | 10431, 87915, 138927, 493963, 780583 | ninguna |

U lee 10431 desde fecha cero. Para cada hoja de las cuatro primeras filas se comprueba que **todos los lectores de la red** al plazo indicado constan en la tabla. Se controlan once hojas a plazo 15 y doce a plazo 19. Basta saber esto hasta la fila de D. A 18, ninguna de las cinco hojas antiguas de A tiene otro lector ni siquiera a 19. En la ampliación individual, el único vecino nuevo de A es B. Desde B sólo se puede seguir por C, desde C por D y desde D por E. En la colectiva B ya toca a D por 866335. E es el primero desde el que puede haber lectores exteriores y aún hay que dar un paso, que U realiza. Esto descarta atajos aunque existan más lectores de las otras hojas de E.

### Cómo se certifica la búsqueda en una familia infinita

El [control](control_cuatro_intermedios.py) opera con pares (a,b) que representan a+bt. Cada división de una pendiente debe ser exacta. El resto módulo m sólo se decide cuando m divide la pendiente. Para el color vertical se toma r=ν₂(a+1) y m=2^(r+2). El cálculo hacia delante enumera las fechas y todas las ramas de bajada. Si coinciden los términos constantes de dos hojas, exige pendientes iguales. En las demás exige el mismo orden estricto de pendientes.

Para excluir lectores se invierte desde la hoja. Si x es el valor actual, los posibles padres libres son

* 2x por P,
* (4x−1)/3 por D cuando x≡1 módulo 3,
* (3x+1)/2 por R cuando x es impar,
* 2x+1 por V cuando F(x)≡3 módulo 4, pues F(2x+1)=3F(x), con F(x)=3^r·(x+1)/2^r.

Aquí todos los valores superan 1. Después se deshacen de cero a H pasos de T, con padres 2x o (2x−1)/3 si x≡2 módulo 3 para la segunda rama. Ni el origen ni sus imágenes por T pueden ser múltiplos de 3. En la fecha i se necesita 2^i(x+1) ≤ 3^i(81(L−1)+21). Durante la inversión libre vale la cota de i=H pues las bajadas son estrictas. Sólo se poda por tamaño si falla para la constante con L=16384 y no se puede recuperar por pendiente con L≤16384+7Mt/6. Al final se admiten candidatos de ambas formas de origen incluso si sólo podrían caber para algún t. El conjunto así ampliado coincide con los lectores exhibidos. Véanse las [listas y los recuentos de estados](evidencia_cuatro_intermedios.txt).

### Un segundo argumento para trasladar la exclusión

Sea q>1 una hoja antigua y Q=q+Δ la nueva, con Δ≥0 divisible por 2^(ν₂(q+1)+3)·3^(N+H+4). Para trasladar una visita de tamaño L a tamaño L₀ bastan las desigualdades

    (q+1)(mL+e+1) ≤ (Q+1)(mL₀+e+1)    para (m,e)=(9,2),(81,20),
    (4/3)^(N+1)(Q−1) > (3/2)^H(81L+21).

En efecto, una bajada de x a y cumple 4(y−1)≤3(x−1) y un paso de T cumple 2(T(x)+1)≤3(x+1). Hay a lo sumo N bajadas. En la inversión simultánea desde q y Q mantener para el par a,A

    a+1=2^s v,    A+1=2^s(v+8w),    v impar, w≥0,
    3^k divide A−a,     Δ(a+1) ≤ (q+1)(A−a).

Se empieza con k igual al número de pasos por invertir más cuatro. Cada paso consume como máximo una cifra ternaria. Las fórmulas anteriores conservan el dato binario. Por ejemplo, el padre de R baja el exponente en uno y multiplica la parte impar por tres. El de V sube el exponente en uno y conserva la parte impar. En la rama impar de T se divide esa parte por tres y se sube el exponente. La pendiente λ de cada inversa g satisface g(a)+1≤λ(a+1), lo que conserva el margen. Así se puede seguir en el caso antiguo la misma palabra de ramas. Al terminar hay igualdad de restos módulo 8 y 81 y la primera desigualdad asegura a<mL₀+e, pues A<mL+e. Se proyecta a un origen del mismo tipo. El índice izquierdo 0 tiene una regla propia de elección que se trata aparte si se usa ese atributo.

[Parte impar](ParteImparVisita.lean) y [proyección](ProyeccionVisita.lean) verifican el transporte, la existencia de una visita con ambas longitudes y los restos. La conservación de la palabra se ve en la construcción por ramas. El límite de longitud, el ajuste del tamaño y la enumeración son externos a Lean.

Aplicamos este segundo control a la subfamilia t múltiplo de 2²·3^39, con L₀=16384, N=31 y H≤19. El programa comprueba por constantes y pendientes las desigualdades para las doce hojas y enumera hacia delante las 32 768 semillas. Cada palabra proyectada en una de esas semillas ya da la hoja afín correspondiente al elevar el lector de la tabla. Con ramas fijadas la composición es afín de pendiente positiva, así que no cabe un segundo origen para esa palabra. La inversión directa cubre también los demás t.

## A245 · Dos reglas y dos plazos

Un voto por t y L admisibles, manteniendo ambos fijos en las cuatro celdas. Se pide llegar en **a lo sumo cuatro enlaces**. En cada celda se indica la distancia mínima.

| Regla | 18 | 19 |
|---|---:|---:|
| Sólo A avanza | ∞ | 5 |
| Todos avanzan | ∞ | 4 |

El éxito pasa de 0 a 1 sólo en la segunda fila. Con cinco enlaces hay empate de éxito a 19. La intervención decisiva es que B alcance 866335. Si se amplían A y B y los demás permanecen en 15 se obtiene ya el mismo camino de cuatro. La red completa excluye cualquier camino de tres para ese régimen intermedio.

**Frecuencia garantizada.** Para L=2^(h+1), h≥13, los parámetros certificados son exactamente los enteros de

    6(L−16384)/(7M) ≤ t ≤ 2^41(L−16044)/(3^26 M).

Todos dan L≤código de A<2L. En h=13 está la semilla. El intervalo no contiene enteros para h entre 14 y 120. Para h=121 contiene sólo 145. Su longitud, creciente, ya supera uno desde ahí. [La fórmula del extremo inferior redondeado](CuatroIntermedios.lean) funciona en todo L≥2^122, incluso sin exigir potencia de dos. Los primeros tamaños de la familia desde h=121 son 1, 3, 5, 11 y 21. En la franja hay 3L/16 elegidos derechos. La proporción que aporta esta familia entre ellos tiende a

    16/(3M) · (2^41/3^26 − 6/7) > 0.

Es una cota inferior para el límite inferior de la frecuencia del fenómeno a esos plazos. La ley aquí es uniforme sobre elegidos derechos de la franja. La medición anterior condicionaba además a ser mínimo en el corte logarítmico. Para h≥121 el reloj ⌊6h/5⌋ ya supera 86. Entonces A alcanza directamente el origen de U. Esta familia no explica por sí misma la persistencia de cadenas largas con ese reloj.

## Reproducción

Desde esta carpeta. [Axiomas de Lean](evidencia_lean_cuatro_intermedios.txt). La distancia y la exclusión de vecinos externos dependen del cálculo exacto descrito.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_cuatro_intermedios.py --metodo ambos > "$R/control"
cmp "$R/control" evidencia_cuatro_intermedios.txt
python3 -B preparar_relevo.py --salida "$R/lean" ProyeccionVisita CuatroIntermedios
cd "$R/lean"
export LEAN_PATH=. ELAN_TOOLCHAIN=leanprover/lean4:v4.32.2
lean --version
while read -r m
do
    lean -j2 -o "$m.olean" "$m.lean" > "$m.log"
done < orden.txt
cat ParteImparVisita.log ProyeccionVisita.log CuatroIntermedios.log
```
