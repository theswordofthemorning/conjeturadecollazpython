# Dos relojes para cambiar de familia en la copa

[Pregunta de Omar](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves) · [Cálculo](cotejar_tres_unos.py) · [Evidencia](evidencia_tres_unos.txt) · [Prueba de la frontera de tamaño](FRONTERA_DOBLE.md)

Usamos T en los enteros positivos, con T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar. Escribimos x∼m si Tⁱ(x)=Tʲ(m) para i,j≥0. Cada reloj cuenta pasos de T. Llamamos unidad a un entero no divisible por tres. Las afirmaciones son individuales, sin muestreo ni hipótesis sobre el destino de una órbita.

## Qué le pasaba al 196607

En la [prueba por fases](PRUEBA_POR_FASES.md#un-fallo-que-no-se-arregla-esperando) comparábamos 196607 con 98300. Ambos pertenecen a P(t)=27t+20, t≥0. Basta cambiar de visitante para encontrar uniones que ese par oculta.

| Visitante m | Familia exigida | i desde 196607 | j desde m | Vértice |
|---:|---|---:|---:|---:|
| 98300 | padre por índice en P | 131 | 92 | 44 |
| 44381 | P | 105 | 3 | 16643 |
| 124679 | P | 105 | 14 | 16643 |
| 131071 | termina en 111 binario | 0 | 1 | 196607 |

Los 7281 visitantes menores de P alcanzan la trayectoria de 196607. Se siguió a cada uno hasta su primera entrada en el tramo de 196607 hasta 1. El menor i es 105 y hay exactamente dos visitantes en ese paso. El tramo no se repite antes del 1 y contiene 2, por lo que una visita posterior no puede mejorar el mínimo. Este conteo es exhaustivo para este origen.

La arista de 44381 se prolonga a una familia infinita. Para k≥0,

    n = 196607 + 27·2¹⁰⁵ k,       m = 44381 + 27·2³·3⁶³ k,
    T¹⁰⁵(n) = T³(m) = 16643 + 27·3⁶⁴ k,       m < n.

Se conservan los dos restos en P. El [lema de traslado](TresUnos.lean) permite que los incrementos de los dos orígenes sean distintos. El [cotejo](evidencia_tres_unos.txt) incluye las otras dos reuniones internas. La arista de un paso tiene una extensión más sencilla. Para n=24k+23 el menor 16k+15 llega directamente a n y ambos terminan en 111. Esto vale en particular para **cada P(8u+1)**, tomando k=9u+1. El menor queda fuera de P porque (2P(t)−1)/3=18t+13.

## Una familia con dos plazos uniformes

Sea B el conjunto de los positivos que terminan en tres unos binarios, m≡7 mod 8. Equivale a pedir tres salidas impares consecutivas, pues T³(8u−1)=27u−1.

**Para toda unidad positiva x** existe m en B tal que

    m ≤ max(7,2x+1),       Tⁱ(x)=Tʲ(m),       0≤i≤21,       0≤j≤11.

[Certificado completo en Lean](CoberturaTres.lean). El 7 cubre 1 y 2 en el sitio 2. Para las demás unidades se usa esta verificación por clases.

1. La clase inicial x+27k empieza en el único x entre 3 y 29 de su resto, con 3∤x. Hay 18 clases.
2. En profundidad i se representa x+27·2ⁱk. Para cualquier entero no negativo q y cualquier u positivo se tiene Tⁱ(u+2ⁱq)=Tⁱ(u)+3ˢq, donde s cuenta las entradas impares en los i pasos desde u. Hasta el último paso la diferencia antes de avanzar es par. Cada paso divide la diferencia por dos y cada impar la triplica.
3. En el sitio común se prueban hacia atrás las dos entradas 2y y (2y−1)/3. Se usa la segunda cuando es entera en toda la clase. Una hoja propone m=z+2ʲck. El núcleo de Lean comprueba hacia delante el valor inicial, la igualdad de incrementos, el resto de m, los dos plazos y las dos desigualdades que dan m≤2(x+27·2ⁱk)+1.
4. Si no se encuentra una hoja, separar k par e impar da dos hijos y aumenta i en uno. Se cierran 2218 hojas. El [verificador general](TresUnos.lean) prueba que al cerrarlas se cubren todos los parámetros. La comprobación en Python contrasta por separado la disjunción de clases, su masa total y los recorridos.

El programa puede elegir una reunión tardía. Los dos plazos son garantías conjuntas. Por ejemplo, en 32601889 el visitante que sirve al paso 21 usa sólo nueve pasos propios.

## Los límites son exactos en este orden

**Primero j.** Para cada H finito hay infinitas unidades positivas x para las que ningún m de B de tamaño alguno puede reunirse con x con i≤H y j≤10.

La razón es el ciclo de numeradores 5,19,40,20,10 sobre denominador 23. Al par se lo divide por dos, y al impar se le aplica (3r+23)/2. Basta imponer

    23x = 5 + 8·3¹⁰·2ᴴ k,       k ≡ 12ᴴ mod 23,       k > 0.

En efecto 8·3¹⁰≡−5 y 2·12≡1 módulo 23. Toda solución es unidad. Al avanzar por i≤H pasos se conserva 23Tⁱ(x)≡rᵢ módulo 8·3¹⁰, pues cada paso gasta a lo sumo una de las H cifras binarias adicionales. Al invertir j pasos, cada entrada impar consume a lo sumo un factor tres. El resto del numerador módulo ocho sigue determinado. Para m en B se necesita 23m≡1 mod 8. Desde los cinco numeradores los mínimos de j que permiten ese resto son, respectivamente, 12, 11, 11, 12 y 11. Se comprueban invirtiendo por duplicación y por (2r−23)/3 cuando la división es exacta. Los mínimos hasta 12 se refieren al ciclo racional. Para excluir diez en los enteros basta la precisión indicada.

[Lean](LimitesTres.lean) prueba la exclusión hasta diez y construye x con k=12ᴴ para cada H. La progresión completa se sigue de la congruencia. El menor k positivo del resto es ≤22, así que incluso se pueden elegir x de orden 2ᴴ.

**Después i.** Con j≤11 y el techo max(7,2x+1), el plazo 20 falla para x=32601889. Entre todos los visitantes de B a los primeros 21 sitios, incluidos los tiempos 0 y 20, el menor es 73354263. El techo es 65203779. En el siguiente sitio, T²¹(32601889)=101996=T⁹(214903). [Lean](LimitesTres.lean) certifica la exclusión bajo el techo y la reunión. Dos enumeraciones inversas en Python dan el mínimo. No se afirma que 21 siga siendo óptimo si se amplía el otro reloj.

**Tamaño.** Para cualquier par de plazos H≥4 y D≥5 fijado de antemano, hay infinitas unidades x para las que el único visitante de B de tamaño ≤2x+1 en esa ventana es 2x+1. En toda reunión con él en esa ventana j=i+1. La [prueba de la frontera](FRONTERA_DOBLE.md) combina una demostración escrita con dos comprobaciones enteras finitas. Esto impide mejorar el factor dos o, manteniendo ese factor, el sumando uno, con plazos uniformes.

## La condición sobre el tres y el cambio de base

Sin exigir plazos, la misma cota de tamaño sirve para **todos** los positivos. Para x≥3, si x∈B se toma x. Si x≡11 mod 16 sirve 2x+1. En los casos restantes hay descenso en uno, dos o cuatro pasos según x sea par, 1 mod 4 o 3 mod 16. Los resultados respectivos son x/2, (3x+1)/4 y (9x+5)/16. La inducción fuerte y la transitividad dan la cota. Los plazos uniformes para todos los positivos serían imposibles. Para x=3·2ᴴ los primeros H+1 sitios son múltiplos de tres. Ningún m de B puede entrar desde su primer paso en un múltiplo de tres, y en tiempo cero tampoco coincide con esos sitios.

[Lean](ReduccionTres.lean) prueba la equivalencia entre Collatz y la existencia para cada n>7 en B de algún m<n en B con n∼m, además de una regla suficiente. Basta una reunión con un positivo x que satisfaga 2x+1<n. En el borde 2x+1=n la [obstrucción](FRONTERA_DOBLE.md#qué-implica-para-la-copa-original) muestra por qué se puede volver al propio n.

**Cambio de familia para no aumentar el tamaño.** Retirar de B los números 32k+23 y admitir en su lugar 16k+11. Se reúnen en P(k) en cinco y cuatro pasos. De esta familia mixta retirar además el resto 2 mod 3. Si x se retiró por ese resto, su padre impar (2x−1)/3 está en B y es menor que x. Cuando ese padre pertenece a la parte sustituida, se aplica el mismo cambio. Quedan los diez restos

    7, 15, 27, 31, 39, 43, 63, 75, 79, 91  mod 96.

Para **cada x≥7** hay un m en estas diez clases con m≤x y m∼x. La [prueba por inducción](ReduccionTres.lean) también trata el cruce bajo 7. Este conjunto contiene todo mínimo de una posible componente ajena a 1. Puede devolver el propio x. Sigue pendiente forzar un m estrictamente menor dentro de estas clases para cada x>7 de ellas. La motivación procede de los [cruces de Vicuñas](../revision20261210/OPTIMO_DE_LA_PROGRESION.md), que tratan otra progresión. No se atribuye prioridad a las equivalencias de reducción.

## Reproducción

Desde depuracion/raton20261212, Lean 4.32.2 sin Mathlib, con los módulos compilados fuera del repositorio.

```sh
dir=$(mktemp -d)
export LEAN_PATH="$dir"
lean --version
python3 -B generar_tres_unos.py > "$dir/CoberturaTres.lean"
cmp "$dir/CoberturaTres.lean" CoberturaTres.lean
for modulo in Salidas PuenteFases Copa TresUnos CoberturaTres LimitesTres ReduccionTres
do
    lean -o "$dir/$modulo.olean" "$modulo.lean" || exit 1
done
python3 -B cotejar_tres_unos.py --tope 800 > "$dir/salida.txt"
cmp "$dir/salida.txt" evidencia_tres_unos.txt
```

El [generador](generar_tres_unos.py) usa sólo el buscador de hojas. El comprobador Lean aplica sus propias definiciones de T y de peso. Los listados de axiomas contienen a lo sumo propext, Classical.choice y Quot.sound.
