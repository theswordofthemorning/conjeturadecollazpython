# La familia P basta para los siete saltos

[La segunda imagen de R y la rama de 20](SEGUNDA_IMAGEN.md) · [Plazos con todos los saltos](RELOJES_LIBRES.md)

[La P original](LECTURA_INTERNA.md#el-enlace-con-la-familia-20-módulo-27) · [Teorema en Lean](FamiliaVeinte.lean) · [Verificador](MultiploRamas.lean) · [Generador](multiplo_ramas.py) · [114 caminos completos](evidencia_multiplo_nueve.txt) · [Los cuatro puentes](CUATRO_PUENTES.md)

## Teorema

En los positivos se usa T(n)=n/2 para los pares y (3n+1)/2 para los impares. La relación u∼v significa Tⁱ(u)=Tʲ(v) para dos enteros i,j≥0 independientes. Los tiempos cuentan iteraciones de T desde cero. Poner R(x)=9x+2 y P(k)=27k+20.

**Collatz equivale a que para cada k≥0 exista un d entre 1 y 7 con P(k)∼Rᵈ(P(k)).**

[Veinte.criterio](FamiliaVeinte.lean) certifica ambas direcciones. La posición d depende del entero elegido. Los relojes no tienen cota fija. La [ley anterior](FAMILIA_ONCE.md) sobre 15k+11 sigue siendo válida. P tiene densidad natural 1/27 entre los positivos, frente a 1/15 de la otra progresión. Son familias distintas. Su intersección es 135k+101. No se ha demostrado que baste su intersección.

## Por qué vuelve a aparecer P

En [Copa](Copa.lean) se proponía conectar P(k) al índice ⌊k/2⌋. Ahora se usan los índices siguientes

    R(P(k))=P(9k+6),
    Rᵈ(P(k))=P((9^d(4k+3)−3)/4).

Además P(k)=R(3k+2). Así, en la [ley para x≡2 módulo 3](SIETE_RELOJES.md), basta pedir acierto en R(x) para todo x de esa clase. El avance de un lugar exige una prueba de suficiencia nueva. Un acierto desde R(x) por sí solo no conecta x con R(x).

## Cómo se verifican los 114 descensos

Sea g(n) la clase de 2n−1 para ∼. Llamamos H(a) a g(a)=g(2a), a≥1. El verificador [MultiploRamas](MultiploRamas.lean) admite cualquier M impar positivo. Recibe una tabla de descensos y usa la hipótesis de acierto únicamente donde 3M divide 4x+1. Aquí M=9, por lo que 4x+1≡0 módulo 27 equivale exactamente a x≡20 módulo 27.

**De los siete saltos a H en los múltiplos de M.** Para a=M·2^s v con v impar, g(2b)=g(3b) permite pasar de a a m=M·3^s v y de 2a a 2m. Si m≡1 módulo 4, H(m) vale por la pareja de dos pasos. En el otro caso m≡3 módulo 4 y se usa

    xᵢ=(9ⁱ·3m−1)/4.

Entonces 3M divide 4xᵢ+1. El [lema de la ventana](BandaSiete.lean) usa los aciertos en posiciones i<2^74 y un bloque de siete ya unido para deducir H(m). El límite acota índices de R. No dice en cuánto tiempo se reúnen las órbitas. Esto prueba H(a).

**De H al descenso.** Para n>1 se busca y<n positivo con g(n)=g(y). Se recorren en ambos sentidos las igualdades incondicionales de [Banda](Banda.lean)

    g(2a)=g(3a),    g(4a−1)=g(a),    g(4a+1)=g(3a+1).

Se admiten además g(a)=g(2a)=g(3a) cuando 9 divide a. Cada vértice es una función entera av+b de v≥0. Para invocar H se comprueba que 9 divida a y b. Se comprueban todos los coeficientes y constantes de cada arista. En el extremo final dv+e se exige d≤a y 0<e<b, o bien e=b=1 con d<a si el origen es mayor que 1.

La búsqueda parte de 36v+r con 1≤r≤36. Las clases que lo requieren se dividen según la paridad de v. Las hojas cubren todas las entradas al módulo común 4608. Hay **114 hojas, 1000 aristas y un máximo de 89 aristas en una hoja**. La inducción fuerte lleva cada índice a 1. La regla recíproca se obtiene reuniendo los positivos en 1.

## Alcance de la comprobación

El [generador](multiplo_ramas.py) busca y comprueba la cobertura de residuos. También ejecuta T por separado en ocho valores de v por hoja y comprueba las invocaciones de H. Las cifras de búsqueda sólo limitan la exploración de caminos. Lean recibe las listas y comprueba las identidades para todo v con el verificador de aristas y el árbol de paridades. No se infiere una identidad universal de un muestreo.

Desde este directorio se reproduce el certificado completo con `sh comprobar_ocho.sh`. Para generar la tabla de Lean sin compilarla basta

```sh
python3 -B multiplo_ramas.py --multiplo 9 --inicio 36 --factor 2048 --nodos 30000 --niveles 8 --lean /tmp/TablaNueve.lean
```

La [continuación](CUATRO_PUENTES.md) reduce las preguntas sobre los tres ciclos negativos a cuatro progresiones de P. El hecho de que todas las entradas necesarias tengan acierto sigue abierto.
