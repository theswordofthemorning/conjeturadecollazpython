# Bastan 21 posiciones por rama de Q

[El primer corte](CORTE_TREINTA_DOS.md) · [Verificador de enlaces](CadenaFases.lean) · [Conclusión en Lean](CorteFases.lean) · [47 instrucciones](pasos_fases.txt) · [Generador](cadena_fases.py) · [Tabla desarrollada](evidencia_cadena_fases.txt)

## Enunciado

Usamos T(n)=n/2 en pares y T(n)=(3n+1)/2 en impares positivos. Escribimos x∼y si Tⁱ(x)=Tʲ(y) con relojes independientes i,j≥0. Para R(x)=9x+2, un acierto en x pide x∼Rᵈ(x) para algún d entre 1 y 7. Sea Q(w)=81w+20.

**Collatz equivale a que haya acierto en Rⁱ(Q(w)) para cada w≥0 con w≢2 módulo 9 y cada i entre 0 y 20.** Equivale también a pedirlo en todos los x con 4≤ν₃(4x+1)<46. Esto reemplaza el corte anterior de 32 posiciones. Son infinitas ramas.

Hay una implicación más localizada. **Si hay acierto siempre que 4≤ν₃(4x+1)<9, entonces x∼R(x) siempre que ν₃(4x+1)≥46.** El primer conjunto usa sólo las primeras tres posiciones de cada rama, y de la tercera únicamente las de valoración 8. El segundo incluye todas las posiciones desde la 21. Falta cubrir el intervalo intermedio para deducir Collatz de la hipótesis más corta.

En efecto, cada Q(k) se escribe Rⁱ(Q(w)) quitando sucesivamente la imagen de R en k, hasta w≢2 módulo 9. La valoración inicial es 4 o 5 y crece en dos por posición. [CorteQ.desde_raiz](TreintaDos.lean) y [CadenaFases.umbral](CorteFases.lean) prueban el paso entre las dos descripciones. La cota 21 mide posiciones en R. Los tiempos de reunión en T quedan libres.

## La referencia común

Fijar t≥1 y poner S(h,p,t)=3^p t−h. Escribimos E(h,p) cuando, para todo t≥1, se tiene

    S(h,p,t) ∼ S(1,68,t).

Las afirmaciones E de esta nota se deducen **bajo la hipótesis de aciertos en las valoraciones 4 a 8**. En los usos de S se verifican argumentos positivos. De entrada E(1,68) es reflexiva. Para subir el exponente en una E conocida necesitamos cambiar t por 3t sin perder la referencia.

La [salida en 126 pasos](CORTE_TREINTA_DOS.md#los-siete-candidatos-llegan-al-mismo-lugar) da v−1∼3^7 v−1 para v=3^68 t. En efecto su origen I(t) tiene valoración 4. Si t es impar y v≡3 módulo 4, se tiene directamente T²(v−1)=T²(3v−1). Si v≡1 módulo 4, se aplica esa igualdad a 3^7 v y se usan los saltos de siete exponentes desde v y desde 3v. En ambos casos v−1∼3v−1.

Si t=2^k u con u impar, tras k pasos en ambos lados se sustituye t por 3^k u y se aplica lo anterior. Así la referencia se conserva al sustituir t por 3t. Por tanto E(h,p) implica E(h,p+1), y por inducción E(h,q) para q≥p. [referencia y alzar](CadenaFases.lean).

## Cómo funciona cada fila

Una instrucción contiene b,L,r con b positivo. El signo de L sólo indica el sentido de la inferencia. Con l=|L| se toma

    x=2^l·3^r t−b.

El verificador exige que b<2^l·3^r, r≥4, que 81 divida 4b−1 y que 3^mín(9,r) no lo divida. Así x es positivo y 4≤ν₃(4x+1)<9. Para d=0,…,7 se itera Rᵈ(−b) bajo la extensión de T a los enteros durante l pasos. Si la salida es −z y se contaron s impares,

    Tˡ(Rᵈ(x)) = S(z,s+2d+r,t).

Para cada d se obtiene un par (z,p) con p=s+2d+r. El acierto en x implica que la salida de d=0 se reúne con al menos una de las otras siete.

- Con L positivo, las siete salidas de los candidatos ya están unidas a la referencia para todo t. Se deduce E para el origen.
- Con L negativo, las siete salidas de los candidatos tienen exactamente la misma pareja (z,p). Ya se conoce E para el origen. Cualquier candidato que haya sido elegido da entonces E(z,p).

Es esencial verificar la coincidencia de las siete parejas al recorrer una fila al revés. Una disyunción de salidas diferentes no permite seleccionar libremente una.

### Ejemplos de la cadena

Las dos primeras filas, con b=867814, dan E(5,66) y E(7,66) desde los exponentes 68 y 75 de la referencia. La tercera da E(1,65). La cuarta tiene b=2118616, l=94, r=6. Su origen da (1,65) y los siete candidatos dan (76,56). Se obtiene E(76,56) en sentido inverso.

Al final, las filas 45 y 46 dan E(125,50) y E(1124,52). La fila 47, con b=66335092, l=84 y r=9, tiene origen (1,46). Los candidatos 1 y 2 dan (1124,52), los otros cinco dan (125,50). Queda E(1,46).

La [tabla desarrollada](evidencia_cadena_fases.txt) conserva los ocho resultados de cada fila. Se usaron 28 desplazamientos distintos, 22 filas directas y 25 inversas. La búsqueda comparó las cotas de exponente alcanzadas en cada fase y conservó las dependencias necesarias para el objetivo (1,46). No se exige que las fases pertenezcan a un ciclo ni se afirma optimalidad del corte.

## Del último enlace al primer salto

Para 4x+1=3^46 t, E(1,46) y E(1,47) dan 4x∼3(4x+1)−1. Como 3(4x+1)≡3 módulo 4, se puede elevar el exponente una vez más por la pareja de dos pasos. Resulta 4x∼9(4x+1)−1=4R(x), de donde x∼R(x). Aquí basta el primer salto. En el [corte anterior](CORTE_TREINTA_DOS.md) se obtenía el cuarto.

Así se recupera la cola a partir de la posición 21 usando sólo las valoraciones 4 a 8. Si además se cubren hasta la posición 20 inclusive, se aplica [Segunda.criterio](SegundaImagen.lean). La vuelta se obtiene en 1.

## Validación

El [generador](cadena_fases.py) usa T con signo, comprueba por separado las órbitas positivas en once valores de t y sólo referencia filas anteriores. Lean usa [Fuego](FuegoOnce.lean) y el cálculo de magnitudes negativas. La tabla generada comprueba los pares para todo t con el núcleo, incluidas las 25 filas inversas. [comprobar_ocho.sh](comprobar_ocho.sh) genera y compila la tabla y compara la evidencia. En Lean 4.32.2, los teoremas principales usan únicamente propext, Classical.choice y Quot.sound.

Para continuar, la [ley positiva](LEY_POSITIVA.md) extrae otra consecuencia de pedir aciertos en ciertas raíces de valoración 4.
