# Camaleonas · Dos mitades con diferencias concentradas

[Diferencias dispersas](FRACCIONES_CAMALEONAS.md) · [Marcas y separación](RANGOS_CAMALEONAS.md) · [Tres niveles](TRES_NIVELES.md) · [Camaleonas](CAMALEONAS.md) · [Control](control_rangos_camaleonas.py) · [Resultados](evidencia_rangos_camaleonas.txt)

Tomamos x entero positivo, T(z)=z/2 en pares y (3z+1)/2 en impares, sin parar al visitar 1. El peso s(j,x) cuenta los impares en las entradas 0,…,j−1. El tiempo se mide en pasos de T. Todo es determinista.

Sea j=uk con peso Q=qk, k≥1, en cualquiera de las tres filas de la tabla. Separamos dos mitades de longitud h=⌊j/2⌋ y dejamos aparte la última entrada si j es impar. Dentro de cada mitad escribimos 0 en cada par y numeramos los impares desde 1. Se comparan marcas en las mismas posiciones relativas.

**Desde k=1 y sin hipótesis externa**, si las marcas coinciden en un intervalo de longitud al menos 4h/5, se cumple la desigualdad de Rozier con C=0. El intervalo puede empezar en cualquier posición. Las diferencias fuera de él son arbitrarias.

**Para todo D fijo, si todas las diferencias se pueden cubrir con a lo sumo D intervalos disjuntos de longitud total L≤h/10, la desigualdad de Rozier vale con C=0 para todo k suficientemente grande.** Los intervalos están en el eje común de h posiciones. Se permite que el número de diferencias crezca proporcionalmente a h. No hay restricción módulo 3 para esta conclusión.

| u | q | h para k=1 | a=⌊9u/50⌋ | d | w |
|---:|---:|---:|---:|---:|---:|
| 654 | 412 | 327 | 117 | 85 | 34 |
| 569 | 378 | 284 | 102 | 120 | 48 |
| 449 | 330 | 224 | 80 | 200 | 80 |

La conclusión precisa, con H la entropía binaria, es

    x ≥ 2^(ak) ≥ 2^((1−H(q/u))uk).

Sólo la segunda prueba usa el [teorema 2 de Evertse](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5). Lean 4.32.2 recibe su consecuencia aritmética como hipótesis explícita. El umbral depende de D y no queda evaluado. El 10 % es una condición sobre las posiciones cubiertas. No es una medida de la fracción de orígenes resueltos. La [hipótesis general de Rozier](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf) y Collatz siguen abiertos.

## Las dos mitades no pueden terminar con los mismos datos

Sea y=T^h(x) y p=s(h,x). Para aplicar la separación a x e y hay que descartar simultáneamente T^h(y)=y y s(h,y)=p. Si se dieran ambas cosas, Q=2p porque Q es par y la entrada sobrante contribuye a lo sumo uno. La periodicidad da 3^p≤2^h y entonces 19p≤12h por 2^19<3^12. Esto excluye la segunda y la tercera fila.

En la primera h=327k, p=206k. Si y visita 1 queda en el ciclo de 1 y 2, ya que vuelve a y en todo múltiplo de h. Eso exigiría 2p≤h+1. Si no lo visita, [la estimación de frecuencia](FrecuenciaSesentaTres.lean) aplicada al período y cancelando y^63 da 63h≤100p. Pero 63·327=20601 y 100·206=20600. Ambas opciones son imposibles. Esta parte está formalizada sin insumos externos en [mitades_distintas](MitadesCamaleonas.lean).

## Un tramo común desde la primera escala

Supongamos que las marcas coinciden en [t,t+ℓ), con 5ℓ≥4h. Escribimos v=h−t−ℓ. Tanto t como v pueden ser cero. La [prueba de la separación](TramoComun.lean) y la [cota del origen](QuintaMitades.lean) están completas en Lean, sin usar Evertse ni abc. El resultado es

    2^(5h) ≤ x^12.

El tramo común contiene un impar. De lo contrario Q≤2(h−ℓ)+1, imposible en cualquiera de las tres filas. En el primer impar común coinciden los ordinales, así que los pesos acumulados son iguales al principio del tramo y al final. Sean a=T^t(x) y b=T^t(y). Si a=b, las dos mitades acabarían con el mismo valor y el mismo peso, lo que ya se excluyó.

Las ℓ paridades iguales dan 2^ℓ ∣ a−b. En efecto, la diferencia entre los valores finales del tramo es 3^s(a−b)/2^ℓ donde s cuenta los impares comunes del tramo. Al ser a≠b y T(z)≤2z se tiene

    2^ℓ ≤ |a−b| ≤ máx(a,b) ≤ 2^t máx(x,y).

Los pesos sólo pueden acabar separados por v o menos, de modo que 2p≤Q+v. Con M=máx(2^h,3^p) se obtiene M^6≤2^(7h+6v+4) por la cuenta de la sección siguiente. Además 2^h y≤3^p x+3^h, por lo que

    2^(h+ℓ) ≤ 2^t (Mx+3^h).

Si Mx≤3^h, al elevar a 17 y usar 3^17≤2^27 tendríamos 17(h+ℓ)≤17(t+1)+27h. Esto contradice t≤h−ℓ, 5ℓ≥4h y h≥224. En el otro caso se acota la suma por 2Mx y se eleva a 12. Tras cancelar potencias de dos,

    x^12 ≥ 2^(12(h+ℓ)−12(t+1)−14h−12v−8) = 2^(24ℓ−14h−20) ≥ 2^(5h).

Como 12ak≤5h en las tres filas, se obtiene x≥2^(ak). La comparación entera entre a y la entropía se detalla más abajo. Esta prueba permite ocupar los dos extremos con diferencias de longitud total hasta h/5. La segunda prueba admite intervalos en cualquier parte de la comparación.

## Cuánto cuesta cubrir una décima parte

Sea R=1+2D. Para r=120R, la [separación por intervalos](RANGOS_CAMALEONAS.md) da con K≥1 independiente de j y x

    2^(29h) ≤ K · 2^(96L) · |x−y|^30.                              (1)

En efecto, se toma la raíz de orden 4R y se usan K^(1/4)≤K y 3^60≤2^96. Las dos mitades difieren en a lo sumo L paridades y por tanto 2p≤Q+L. Para M=máx(2^h,3^p) tenemos

    M^6 ≤ 2^(7h+6L+4),            2^h |x−y| ≤ Mx+3^h.

Para la primera, las tres comparaciones enteras 3^(6q)≤2^(7u) dan 3^(12p)≤2^(7j+12L) y j≤2h+1. La segunda usa 2^h y≤3^p x+3^h. Multiplicamos (1) por 2^(30h) y distinguimos dos casos.

- Si Mx≥3^h, al acotar la suma por 2Mx y usar M^30≤2^(35h+30L+20) resulta 2^(24h)≤K·2^(50+126L)·x^30. Como 10L≤h, basta restar 126L para conservar al menos 11h en el exponente izquierdo.
- Si Mx≤3^h, al usar 2·3^h y 3^30≤2^48 resulta 2^(11h)≤K·2^(30+96L). Es imposible si K·2^50<2^h y 10L≤h.

En particular, bajo ese umbral de tamaño para K, [tamano_decima](DecimaMitades.lean) demuestra

    2^(11h) ≤ K·2^50·x^30.                                        (2)

Si sólo difieren D posiciones en total se puede usar la versión más precisa sin 2^(96L) en (1). La [cota para D posiciones](TamanoMitades.lean) vale en todas las escalas y da 2^(12j)≤2^12·(K·2^(50+30D))³·x^30, es decir, x≥c(D)·2^(2j/5).

## Qué queda para Collatz

Para k>⌊log₂(K·2^50)⌋ tenemos K·2^50<2^k≤2^h. En cada fila se comprueban exactamente

    (30a+1)k ≤ 11h,          2^u q^q (u−q)^(u−q) ≤ 2^a u^u.

Así (2) da x≥2^(ak) y la segunda desigualdad da la [cota de Rozier sin prefactor](ReduccionMitades.lean). Para el criterio de los [tres niveles](TRES_NIVELES.md) basta lo siguiente para **algún D fijo**.

Para cada A,B naturales existe un mismo k≥B para las tres filas tal que todo x positivo coprimo con 3, con s(uk,x)=qk y cuyas diferencias **no** admiten la cobertura indicada, verifica

    3^(wk) x > 27 · 2^(dk) A.

En efecto, se aumenta B para que 2^k supere a K·2^50 y a 27A. En los casos que admiten cobertura se usa la cota recién demostrada y el margen 2^(d+1)u^u≤3^w·2^u q^q (u−q)^(u−q). El resultado [suficientes_lejos](ReduccionMitades.lean) aplica la reducción previa. No se ha probado la condición restante. Tampoco se puede escoger D creciente conservando el mismo K.

## Mismo peso, mismo número de diferencias y distinta cobertura

Sea b=⌊h/20⌋. Ponemos b parejas 10 en la primera mitad y 01 en la segunda, en las mismas posiciones. Completamos los huecos de ambas con h−Q/2−b ceros seguidos de Q/2−b unos. Si sobra una entrada, vale cero. Cada pareja vuelve a igualar los pesos parciales. Hay exactamente 2b diferencias.

* Si las parejas empiezan en 0,2,…,2b−2, basta un intervalo de longitud 2b. La cantidad mínima de tramos de imitación crece al menos linealmente, pues hay una racha de h−Q/2−b ceros y ninguna de las quince fases admite cuatro ceros seguidos.
* Si empiezan en 0,20,…,20b−20, unir dos parejas cuesta 18 posiciones adicionales. El presupuesto ⌊h/10⌋ es 2b o 2b+1. Se requieren b intervalos.

Ambas palabras se realizan por levantamiento de paridad. Si el representante es múltiplo de tres se suma 2^j. Para la primera fila con k=1, ambas tienen 32 diferencias. En el ejemplo compacto bastan 32 posiciones y un intervalo. En el disperso hacen falta 16 intervalos. La cobertura por un solo intervalo costaría 302 posiciones.

Para comprobar la longitud mínima con D≥1 intervalos basta quitar del tramo entre la primera y la última diferencia los D−1 huecos interiores más largos, o todos si hay menos. Cada corte adicional puede ahorrar como máximo el hueco entre dos diferencias sucesivas y cualquier conjunto de esos huecos puede quitarse a la vez. El control contrasta 9217 casos contra todos los cortes hasta h=10. También realiza 27 palabras para k=1,2,8 y mide los tramos de imitación. Los ejemplos dispersos demuestran el límite del criterio de cobertura. Todos los testigos ensayados cumplen la cota de Rozier. El [criterio de la fracción interior](FRACCIONES_CAMALEONAS.md#el-intercambio-cada-veinte-posiciones) demuestra la cota para el ejemplo cada veinte en las tres filas y en todas las escalas.

En el caso del tramo común se realizaron 36 palabras para k=1,5 con el tramo al principio, en el interior y al final. En 18 palabras la longitud es ⌈4h/5⌉, incluidas tres con igualdad exacta 5ℓ=4h. En las otras 18 falta una posición. Se comprueba la clasificación de todas y la cota con divisibilidad para las 18 cubiertas. El control no establece que el umbral sea óptimo.

Desde esta carpeta se reproduce el cotejo con

    python3 -B control_rangos_camaleonas.py --hasta 64 --plazo 20 --coberturas 10 --escalas 1 2 8 --bordes 1 5

El [control del frente](comprobar_clases.sh) comprueba la salida y compila los nueve módulos de estas dos notas y los siete de fracciones con impresión de axiomas.
