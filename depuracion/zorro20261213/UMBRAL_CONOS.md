# Ratón, Leonas y Cigarras · Qué cambia con el exponente 0,91

16 de diciembre de 2026 · [Tabla de nivel 20](TABLAS_CONOS.md) · [Clase estable](TRES_DESDE_ONCE.md) · [Obstrucción de plazo](LEY_COMUN.md)

**Para cerrar toda la copa bastaría certificar, entre los x=9k+2 hasta X, una reunión con algún Rᵈ(x) salvo X^(0,91+o(1)) excepciones.** Se permite escoger d de 1 a D(x) con D(x)=max(1,⌊√(log₂ log₂ x)/141⌋). También sirve cualquier D fijo. Se cuentan todos los casos en que el certificado no decide. La cota superior sigue abierta.

T divide por dos al par y lleva el impar a (3n+1)/2, continuando después de 1. La reunión permite dos relojes de T cualesquiera, incluyendo cero. Cada salto aplica R(x)=9x+2. Todos los orígenes, plazos y distancias son enteros, con k≥0. Escribir U(X) para el número de x indicados sin ninguna reunión admisible. La notación de cota significa U(X)≤X^(0,91+η) desde cierto umbral para **cada** η>0.

## 1. Por qué se puede perder un factor subpolinómico

La [tabla de 1 162 261 467 filas](TABLAS_CONOS.md) y el [margen de las desigualdades](CONOS_UNIFORMES.md#5-aprovechar-el-margen) dan un s>0,91, s<1, común a todas las identidades. Cada clase de reunión contiene al menos c·Xˢ positivos hasta X desde cierto umbral. La constante c>0 puede depender de la clase.

Sea A(N) la cuenta de q=12k+11≤N para los que 9k+8 y R(9k+8) jamás se reúnen. Si A(N)≤N^(0,91+o(1)), elegir 0,91<t<s. La [equivalencia de escalas](ESCALAS.md#el-recuento-y-las-dos-direcciones) da una clase C con O(Nᵗ) excepciones hasta N. Otra clase necesitaría al menos cNˢ elementos. Por tanto C es la única y contiene al 1.

Para la familia estable usar la [transferencia con catorce hojas](TRES_DESDE_ONCE.md#pasar-del-primer-salto-a-varios). Tomar

    m=⌊0,995 log₂ log₂ N⌋,   M=2ᵐ,   Z=9ᴹ(2304N+1).

Entonces M=N^o(1), Z=N^(1+o(1)). Con pₘ=99√2/√m+2200/m se cumple

    D(Z)pₘ → 99√2/(141√0,995) < 1.

Se requiere sólo 2·99²·1000<141²·995. En cada una de las primeras M posiciones el tope real es a lo sumo D(Z), de modo que A(N)≤3M U(Z) para N suficientemente grande. Por tanto U(X)≤X^(0,91+o(1)) implica la misma cota para A. Ya no se necesita el ahorro adicional de la [primera prueba con distancia creciente](TRES_DESDE_ONCE.md#una-distancia-que-crece-con-cada-origen). En sentido inverso, si todos llegan a 1, ambas cuentas son idénticamente cero.

El tope de distancias crece muy despacio. Por ejemplo para permitir dos se exige log₂ log₂ x≥282² con esta elección. Para cada distancia máxima fija, por grande que sea, se puede usar directamente M fijo y suficientemente grande. Los relojes de T son independientes del tope de distancias.

## 2. Cuánto hay que vigilar si se dejan huecos entre grupos

Usar B(Y) para los mismos fallos que A en Y≤q≤18 874 368Y. Si Collatz falla, entonces

    max {B(W)/W^0,91 : W=2ⁱY≤Y⁷⁹, i≥0} → +∞    al crecer Y.

Se aplica la [desigualdad de dos extremos](VENTANA_ESCALAS.md#3-una-desigualdad-finita-entre-dos-extremos). En su notación, si ese máximo se mantuviese acotado sobre una subsucesión, se obtendría para el último Z>Y⁷⁹/2

    D=O(Y^0,91 ln Y),    τ=O(Y^(−0,09)),    ε(Z)=O(Y^(−7,11) ln Y).

D aquí cuenta cambios de color. Con H=⌊Y⁷⌋ el mismo argumento de aproximación con [la cota de Rhin](VENTANA_ESCALAS.md#4-elegir-el-extremo-final) da un denominador q entre H^(1/7,616)/2 y H. Como 7>0,91·7,616, supera 12(D+1) para Y grande y qε(Z)=o(Y^(−0,09)). La desigualdad forzaría P(Y)=O(Y^0,91) para el color menos frecuente, contradiciendo la cota de las clases. El grupo de bandas crece respecto al de exponente 0,84. A cambio se admiten más fallos por banda.

Sin la cota externa de Rhin se pueden escoger los inicios. Para aproximantes reducidos p/q a log₂(3/2) de error ≤1/q² tomar Y=⌊q^(25/23)⌋ y usar sólo hasta Y¹². Ahora q tiene orden Y^0,92 y qε(Z)=O(Y^(0,92−1,08) ln Y). Basta el mismo cálculo.

## 3. Qué no mejora

La [ley común](LEY_COMUN.md) deja Ω(2^(0,918h)) pendientes en cada familia para 2ʰ≤k<2^(h+1) con h+⌊79h/1000⌋ pasos, aun permitiendo todas las distancias. Sigue por encima de 2^((0,91+o(1))h). En cambio la [antigua barrera de un quinto](PLAZO_QUINTO.md) para el par directo daba exponente 0,847. Esa comparación dejó abierta la pregunta sobre 6h/5. La [cota posterior para la continuación real](CONTINUACION_REAL.md) la resuelve. Incluso en 5h/4 quedan Ω(2^(0,918h)) pendientes al ensayar todos los saltos.

El 72,62625 % de [reducción en los 6800 padres](TRES_SITIOS.md) mide otras familias y otro tipo de enlace. Aquí se mejora cuánto se puede dejar sin resolver al intentar una demostración global. No se aumenta esa cobertura. Los argumentos asintóticos de esta ficha son escritos.
