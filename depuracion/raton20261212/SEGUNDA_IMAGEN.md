# La segunda imagen de R y la rama de 20

[Continuación con 21 posiciones](CORTE_FASES.md) · [La ley positiva](LEY_POSITIVA.md)

[Corte de 32 posiciones](CORTE_TREINTA_DOS.md) · [Familia P](FAMILIA_VEINTE.md) · [Ventana de saltos](ENLACE_SALIDA.md) · [Prueba de Mersenne](PRUEBA_MERSENNE.md) · [Plazos óptimos](RELOJES_LIBRES.md)

## Una de cada tres entradas de P

Sean T(x)=x/2 si x es par y (3x+1)/2 si es impar, para x positivo. Escribimos x∼y si Tⁱ(x)=Tʲ(y) para ciertos i,j≥0 independientes. Un acierto en x significa que x∼Rᵈ(x) para algún d entre 1 y 7, con R(x)=9x+2. Admitimos cero como índice o semilla de R. Sólo preguntamos por órbitas de T desde positivos.

**Collatz equivale a que haya acierto en cada Q(k)=81k+20, k≥0.** Esta vez Q(k)=P(3k)=R²(k). Por ejemplo, la semilla 0 da 20 y la semilla 1 da 101. La familia admite la sustitución de la semilla por Rⁱ(k), porque Rⁱ(Q(k))=Q(Rⁱ(k)). Véase [SegundaImagen](SegundaImagen.lean).

La reducción usa el mapa de todos los índices de g(a)=[2a−1] para ∼. Escribimos H(a) para g(a)=g(2a). El argumento de [Multiplo.suficientes](MultiploRamas.lean) para M impar sólo requiere aciertos cuando 3M divide 4x+1. Con M=27, esa divisibilidad equivale a x≡20 módulo 81. Al suponer los aciertos se obtiene H(a) en los múltiplos de 27. Hasta aquí no se obtiene H fuera de ellos.

Para cerrar el paso se certifica que, con esa hipótesis, todo a>1 se reúne en g con un índice positivo menor. Esto permite la inducción fuerte de [Multiplo.equivalencia](MultiploRamas.lean). La recíproca es inmediata reuniendo los dos lados en 1. El certificado es independiente de la tabla previa para M=9.

## Los 213 caminos

El [certificado](caminos_veintisiete.txt) tiene una fila por familia av+b, con 1≤b≤a y v≥0. Los dos primeros campos son a y b. Cada cifra de la última columna aplica a todo el índice z la correspondiente operación en el orden de [PASOS](banda_doce.py).

| Cifra | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| Nuevo índice |4z−1|(z+1)/4|(3z+1)/4|(4z−1)/3|2z/3|3z/2|2z|3z|z/2|z/3|

Las seis primeras son las relaciones de [Banda](Banda.lean) en ambos sentidos. Las cuatro últimas exigen que los dos coeficientes del índice menor sean divisibles por 27. Toda división tiene resto cero por separado en la pendiente y la constante. Si el extremo es dv+e se verifica d≤a y 0<e<b, o bien e=b=1 y d<a cuando av+b>1. Por ejemplo, la fila `12 3 1` da 12v+3 → 3v+1.

La búsqueda en anchura partió de módulo 12, separando por paridad del parámetro cuando faltaba un camino. Se pueden volver a buscar las hojas con [multiplo_ramas.py](multiplo_ramas.py), M=27, inicio 12, factor 123456, 500000 nodos y 12 niveles. La reproducción habitual lee directamente las palabras. Las 213 clases cubren sin solaparse los 24576 restos del período común. Suman 8862 aristas y la más larga tiene 182. El [control](control_veintisiete.py) reconstruye las listas, verifica cobertura y contrasta las aristas sobre ocho valores de v mediante el mapa T. La tabla generada usa `Multiplo.cert` y `Multiplo.dos` para verificar cada paso y todas las particiones en el núcleo de Lean.

## Qué cambia en las otras equivalencias

En Q también basta la [ventana de tamaño variable](ENLACE_SALIDA.md#la-cota-puede-depender-del-origen) para cada origen. Además, dado G≥1, Collatz equivale a pedir para cada k≥0 que exista g entre 1 y G con

    v−1 ∼ 3^g v−1,    v=81(4k+1).

En efecto v=4Q(k)+1 y el salto resultante es ⌈g/2⌉. Basta el argumento de vuelta desde el bloque de reunión en Q. El punto delicado sigue siendo demostrar el acierto en cada posición. La reducción anterior de las [22 clases de P](FRANJA_VEINTE.md) usa orígenes auxiliares en P. No se ha supuesto que puedan retirarse las mismas clases dentro de Q.

## La prueba de Omar en una sola rama

Sea yₙ=Rⁿ(20)=Q(Rⁿ(0)), n≥0. Se tiene

    4yₙ+1 = 3^(2n+4),
    T^(B+2)(2^B−1) = yₙ     para B=2n+3 y B=2n+4.

Tras B pasos se obtiene 3^B−1. Cuando B es par faltan dos divisiones. Cuando es impar se usa T²(w−1)=T²(3w−1) para w≡3 módulo 4. Los exponentes 1 y 2 se comprueban aparte.

**Que lleguen a 1 todos los Mersenne positivos equivale a que haya acierto en cada yₙ.** También equivale a yₙ∼yₙ₊₁ para todo n. Para pasar de los siete saltos a los vecinos, [Retiro.par_tres](RetiroSiete.lean) usa los aciertos de las siguientes 2^48 posiciones contando la actual. Cada yₙ es par y vale 2 módulo 3. Los vecinos propagan la llegada de y₀=20, que tarda seis pasos. La vuelta reúne en 1. [RamaVeinte](RamaVeinte.lean) certifica además la variante con ventana variable. Por [PruebaM.cola](PruebaMersenne.lean) se trata también de la llegada de todos los 27·2^A−88 para A≥8.

El resultado ubica la pregunta de Mersenne en una única rama del mismo criterio que usamos para todo el árbol. Probar los aciertos de esa rama sería suficiente para Mersenne. Para Collatz falta cubrir todas las semillas. [Hay plazos mínimos arbitrariamente grandes aun admitiendo cualquier d positivo](RELOJES_LIBRES.md).

## Reproducción

Desde este directorio, [comprobar_ocho.sh](comprobar_ocho.sh) genera la tabla, compila los módulos y compara los controles. La tabla se puede reconstruir por separado con

```sh
python3 -B control_veintisiete.py caminos_veintisiete.txt --lean /tmp/TablaVeintisiete.lean
```

Lean 4.32.2 declara únicamente propext, Classical.choice y Quot.sound en los teoremas principales. El [control independiente](control_rama_veinte.py) incluye 256 pares de exponentes, desde B=3 hasta B=514, y los bordes B=1,2. [Evidencia](evidencia_rama_veinte.txt).
