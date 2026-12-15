# Tritonas y Ratón · Qué preguntas se pueden sustituir por descenso

14 de diciembre de 2026 · [Treinta intercambios](TRES_MARCAS.md) · [La salida de 14 pasos](FUERA_MARCAS.md) · [Recorrido](RECORRIDO.md)

La [inducción por marcas](TRES_MARCAS.md#la-reducción-ponderada) pedía P en todas las entradas exteriores a las treinta filas. Basta conservar, entre ellas, las que pueden recibir una salida de las filas y las que sobreviven a una prueba de descenso desde el origen. [La equivalencia con Collatz](DescensoMarcas.lean) vale para cada plazo D.

| D, pasos desde 3x+2 | Densidad de preguntas en S |
|---:|---:|
| Sin sustitución | 82,523268 % |
| 12 | 40,302176 % |
| 14 | 37,495030 % |
| 16 | 36,436280 % |
| 32 | 31,138914 % |
| 64 | 29,353102 % |
| 128 | 29,052629 % |
| 256 | 29,038456 % |
| Límite de estas densidades | 29,038386 % |

Porcentajes redondeados de [fracciones exactas](evidencia_descenso_marcas.txt). El límite corresponde a esta regla de selección. La [inducción simultánea](DOS_DESCENSOS.md) permite aplicar también una prueba de descenso dentro de la imagen. La densidad se mide sobre S, sin atribuir una ley probabilística a una trayectoria ni concluir que las preguntas restantes tengan respuesta positiva.

## Origen y norma de selección

T divide por dos al par y lleva al impar a (3n+1)/2 en los positivos, aun después de 1. P(x) pide que x y 3x+2 se encuentren con relojes independientes. Para x∈S, es decir x≡8 módulo 12, sean k=v₃(x+1), a=(x+1)/3ᵏ y U=2ᵏa. Se usa el origen

    n=2U−1,    Tᵏ(U−1)=x,    Tᵏ⁺¹(n)=3x+2.

Sea I el conjunto de sitios que se obtienen de **alguna** salida y de las treinta filas por cero o más pasos impares comunes. En otras palabras, x+1=3ʲb e y+1=2ʲb para algún j≥0. Se usa la selección ponderada anterior con pesos 13,21,43 y se le añade la condición

    x∈I   o bien   Tⁱ(3x+2)≥n para todo 0≤i≤D.

En la propia unión de las treinta filas no se pierde ninguna pregunta seleccionada antes. En efecto, si x quedó seleccionado allí y k≥5, tiene una marca que ya pertenece a I, como se demuestra abajo. Con estos pesos todos los umbrales de fallo exigen k≥5.

**Prueba de la equivalencia.** La imagen I es estable bajo otros pasos impares comunes por coprimalidad. Dentro de la inducción por rango cₐ(z+1) se exige ahora z∈I. La entrada par obtenida desde z sigue en I. Si se usa una salida y y se escoge una entrada w de menor rango a partir de ella, w vuelve a estar en I por definición. Por tanto la hipótesis de selección basta para resolver toda entrada en una de las treinta filas, esté o no en I. Son [continua e internas](DescensoMarcas.lean).

Para el paso exterior, por [la reducción a 3 y 7](../raton20261212/Contraofensiva.lean), basta que cada n≥2 de esos restos módulo 12 se reúna con un menor. Se escribe (n−1)/2=z y z+1=2ᵏa con a impar. Se tiene k≥1 y 3∤a por los dos restos de n. Al cabo de k pasos impares desde z aparece x=3ᵏa−1. Esto justifica que n sea exactamente el origen dado arriba. Si x≡2 módulo cuatro hay fusión inmediata de la pareja en dos pasos. En caso contrario x∈S. Si P(x) vale, n se reúne con z. Si no se ha probado P y x está fuera de las treinta filas, o la selección lo pide o hay un sitio menor que n en el recorrido derecho. [TresMarcas.Treinta.descenso](DescensoMarcas.lean) formaliza ambas ramas.

## Cuáles son las entradas que reciben una salida

En una fila x₀=R+2ᴸt, y=Y+3ᵖt, la pertenencia de x₀ a S fija t módulo 3. Las marcas de salida se conservan al normalizar. Recíprocamente, para k≥2 las tres marcas admitidas M, N, O están cubiertas en su totalidad. Para M se toma y+1=9·2^(k−2)a. La condición U≡1 módulo tres garantiza que y=8+9t con 3∣t y t≥0. Para N y O sirven las inversas exactas de las filas [de 1052](RUPTURA.md#la-inversa-identifica-exactamente-la-marca) y [de 740](TRES_MARCAS.md#mapa-y-primera-pérdida). En conjunto dan 29 de las 54 unidades módulo 81.

Para k=1 se necesita que y sea ya x. Sólo contribuyen filas con v₃(y+1)=1. Si t₀ es el primer parámetro físico, U recorre la progresión

    2(Y+1+3ᵖt₀)/3 + 2·3ᵖ ℕ.

En S, U es siempre 6 módulo ocho para k=1. Así, salvo un conjunto inicial finito, basta la congruencia módulo 3ᵖ. Al reunir las progresiones módulo 729, el [control](control_descenso_marcas.py) encuentra exactamente los levantamientos de 14 restos módulo 81,

    1, 7, 16, 19, 25, 28, 34, 43, 46, 52, 55, 61, 70, 79.

Dado k, las 54 unidades son equiprobables por densidad natural. Como k=1 pesa 2/3 y k≥2 pesa 1/3, I ocupa (2·14+29)/(3·54)=19/54 de S. Estas condiciones son independientes de cualquier prefijo binario fijo en S a efectos de densidad.

## Conteo exacto para plazos finitos

En el recorrido derecho, pᵢ cuenta las entradas impares en [0,i). En cada clase de paridades fija, el cociente (Tⁱ(3x+2)+1)/(3x+3) es al menos 3^pᵢ/2ⁱ y tiende a esa pendiente. Basta observar que T(u)+1 es 3(u+1)/2 en un impar y (u+1)/2+1/2 en un par. Para k fijo y prefijo fijo, persistir sin descenso equivale, salvo un conjunto finito, a exigir

    3^(pᵢ+k+1) ≥ 2^(i+k+1)     para todo 0≤i≤D.

Las excepciones finitas a k fijo no aportan densidad ni al sumar todos los k, porque k≥K pesa 3^(1−K). El cálculo de densidad no sustituye el test físico para un individuo.

Para D≥12 se excluyen las treinta filas al contar estos prefijos. Quedan 845 de los 1024 restos binarios iniciales. Se guarda el peso y el mínimo k=K que respeta todas las desigualdades anteriores, empezando en uno. Al prolongar la palabra cada bit está disponible una sola vez por levantamiento binario. Un impar conserva K y un par puede aumentarlo. La contribución de los casos que no están en I con k≥K es 35/54 si K=1, y 25/(54·3^(K−1)) si K≥2. Se toma la suma sobre los prefijos con denominador 2^(D−2).

A este exceso se añade la densidad fija de las preguntas en las treinta filas y la parte de I exterior a ellas,

    B = 106072784359937/128536820158464 − (845/1024)(35/54)
      = 37325018586887/128536820158464.

Una comprobación independiente usa diferencias de alturas físicas de dos levantamientos en todos los prefijos exteriores a 12, 14 y 16 pasos.

### Límite y error

Si δ_D es la densidad de preguntas a plazo D≥12, se tiene

    0 ≤ δ_D−B < (3/2)(483/500)^(D−2).

Basta exigir la desigualdad de persistencia en el último paso y extender el conteo de exceso a todo S. La raíz cuadrada de (3/2)^(k+1)·3^p_D/2ᴰ es entonces al menos uno. La media del factor (3/2)^((k+1)/2) vale 1/(1−1/√6) al sumar 2/3ᵏ. En el derecho las dos primeras paridades son 01. Las sucesivas tienen pesos iguales e independientes en el conteo de restos porque el coeficiente inicial tres es impar. La media de la raíz de la pendiente es por ello

    (√3/2) [(1+√3)/(2√2)]^(D−2).

Las dos medias se multiplican por coprimalidad. El prefactor total es menor que 3/2 y la base menor que 483/500. Esto demuestra el límite. No se intercambia la densidad natural con una intersección infinita de condiciones.

## La fila sin fusión a plazo uniforme

En la [rama de 14 pasos](FUERA_MARCAS.md) con x=175100+196608t e y=70120+78732t, se llega a y/4 en el paso 16 desde 3x+2. El descenso en esa fecha equivale a

    3ᵏ(y+4) < 2^(k+3)(x+1).

Comparando coeficientes y constantes se cumple para k=7 y falla para k=8. Por monotonía el criterio es k≤7. Esta clase es exterior a las treinta filas. La fracción de la rama que queda fuera de I y tiene ese descenso es 35/54−25/(54·3⁷)=38260/59049 por densidad relativa. La misma fracción vale en cada subclase con 2ʰ∣y para h≥2 fijo. La exclusión de la reunión durante h pasos adicionales es compatible con que el origen ya haya descendido.

## Verificación

Desde esta carpeta tras [compilar Treinta](TRES_MARCAS.md#evidencia-y-límite) con el mismo `LEAN_PATH`,

```bash
set -eo pipefail
lean -R .. -o "$LEAN_PATH/DescensoMarcas.olean" DescensoMarcas.lean
python3 -B control_descenso_marcas.py --hasta 256 | diff -u evidencia_descenso_marcas.txt -
```

Lean 4.32.2 verifica la reducción para D arbitrario y las consultas de axiomas dan sólo propext, Classical.choice y Quot.sound. La identificación modular de I, las densidades, el criterio de la fila 14 y la cota exponencial son argumentos escritos y cálculos exactos.
