# El primer plazo exacto en vecinos de P y en exponentes de Mersenne

[Plazos previos](VECINDAD_P.md) · [La pregunta de Mersenne](PRUEBA_MERSENNE.md) · [Control entero](control_separacion.py) · [Evidencia](evidencia_separacion.txt)

## Qué se minimiza

T divide al par por dos y envía al impar a (3n+1)/2, sin detenerse en 1. El peso sᵢ cuenta las salidas impares en i pasos de T. Usamos R(x)=9x+2, x positivo, C impar positivo y m≥0. Sea F(x,m,C) el mínimo de max(i,j) entre todos los t≥1, 1≤d≤7 e i,j≥0 tales que

    y=x+2^m C t,    Tⁱ(y)=Tʲ(Rᵈ(y)).

Los relojes se eligen independientemente. La [construcción previa](VecindadP.lean) garantiza que el mínimo existe. Tomar C=27 conserva la familia P de resto 20 módulo 27. El plazo inferior vale para cada vecino. El superior elige una progresión de vecinos.

## Mínimos sin premisas externas

Sea Y(j)=27·2^54·9^j−16180. El [núcleo de Lean](MargenCiclo.lean) certifica las dos fórmulas para todo C impar positivo.

| Origen x | Rango suficiente | F(x,m,C) |
|---|---|---|
|2828|m≥148|m+10|
|Y(12)=137370551967459378662586958028|m≥872|m+21+(m mod 2)|

Por ejemplo, con m=148 y C=27, t=719 y d=7 dan una cita en el paso 158 para el primer origen. Antes de ese plazo ningún t positivo sirve con ningún salto. El constructor anterior medía m+15 para d=1. Son objetivos diferentes.

También se puede exigir que el vecino siga en la sucesión exponencial. Fijemos s≥815, j=12+2^s t, t≥1, m=s+57 y ε=m mod 2. Al minimizar sobre los t y los dos relojes se obtiene lo siguiente.

| Pareja | Mínimo de max(i,j) |
|---|---|
|Y(j), Rᵈ(Y(j)), eligiendo 1≤d≤7|m+21+ε|
|Y(j), R(Y(j))|m+40+ε|
|Z_B, Z_(B+4), con Z_B=3^B−1 y B=56+2^(s+1)t|s+43+ε|

**Coste del primer salto.** Hay exactamente 19 pasos de diferencia entre los dos primeros óptimos. Pueden alcanzarse en t distintos. Para cada fila existe una clase completa de t que alcanza el mínimo con relojes iguales. Para la primera el módulo es 2^(21+ε) y para las otras dos, 2^(40+ε). En s=815 el control halla los residuos 1 065 859 para d=3 y 328 932 771 199 para d=1. [Índices y traducción a Z](MargenY.lean).

La tercera fila mide los pasos **desde el final de las subidas iniciales** de 2^B−1 y 2^(B+4)−1. Cada uno tarda B y B+4 pasos respectivamente en alcanzar su Z. La prueba sigue siendo existencial en t. No da llegada a 1 para cada B ni resuelve el [criterio universal](PruebaMersenne.lean).

## Separar dos relojes

Sea H=m+k, k≥0. Escribamos X_d=Rᵈ(x), y_d=Rᵈ(y), v=Ct. Así y_d=X_d+2^m 3^(2d)v. Incluimos d=0 para el origen. Al reloj i≤H le asociamos

    p=sᵢ(y_d)+2d,    A=2^(H−i) 3^p,
    U=3^m v,         E=2^H X_7.

La cota entera [rama](MargenSeparacion.lean) da

    A U ≤ 2^k 3^m Tⁱ(y_d) ≤ A(U+E).

Para verlo, hasta u=min(i,m) las paridades se conservan. El iterado es Tᵘ(X_d)+2^(m−u)3^(sᵤ(X_d)+2d)v. Por inducción en u,

    3^u Tᵘ(z) ≤ 2^u 3^(sᵤ(z)) z,    z≥1.

El paso impar usa 3(3z+1)/2≤6z. Esto acota el término independiente al sustituir 3^(m−u) por 4^(m−u). En los r=i−u≤k pasos restantes, empezando en a+b con a≥1 y peso adicional w, se tiene

    3^w b ≤ 2^r Tʳ(a+b) ≤ 3^w (b+2^r a).

La desigualdad se obtiene por inducción multiplicando por 3 y sumando 2^r cuando la salida es impar. Sustituir a=Tᵘ(X_d) y b por el incremento da la cota anunciada.

Si cada par de coeficientes distintos A<B en juego satisface A(D+1)≤BD y DE<U, los intervalos son disjuntos. En efecto, solapamiento exigiría BU≤A(U+E), luego U≤DE. En una reunión se igualan los coeficientes. Por factorización única se igualan **ambos relojes y los pesos ajustados**. Podemos avanzar juntos hasta H conservando las igualdades.

### Dos formas de justificar D

1. **Para los ejemplos, sólo enteros.** Si las ocho órbitas están en {1,2} al paso n, los pesos de sus vecinos hasta H satisfacen

       i ≤ 2sᵢ(y_d)+n+k+1,    2sᵢ(y_d) ≤ i+n+k+1.

   Hasta n basta 0≤sᵢ≤i. En el ciclo hay un impar cada dos pasos. A partir de m quedan a lo sumo k paridades nuevas. Con n+k≤990, los exponentes (a,p) del coeficiente satisfacen |a+2p−H|≤1020. Para comparar dos coeficientes cancelamos potencias comunes. Cuando los factores restantes son 2^l y 3^r se tiene 2r≤l+2040. Si l≥8192, entonces 4^l≥3^(l+2048) por 4^4≥3^5, luego 2^l≥2·3^r. Si l<8192 ambos exponentes son ≤8192. Los casos con factores sobrantes en un solo lado tienen razón al menos dos.

   [MargenFinito](MargenFinito.lean) prueba la separación con D=32768 recorriendo las potencias en orden creciente. En cada comparación avanza la potencia menor, pues ya queda separada de todas las mayores del otro lado. El certificado de 16 384 comparaciones usa `decide +kernel`. Por separado, Python encuentra D mínimo 22907 en la caja de exponentes hasta 8192, en 2^1054 y 3^665. La condición 32768·2^(m+k)X_7<3^m se verifica en los extremos iniciales requeridos y persiste al aumentar m. [MargenCiclo](MargenCiclo.lean) y [MargenY](MargenY.lean) sólo la necesitan para excluir el plazo anterior al óptimo.

2. **Para x positivo arbitrario, prueba escrita con Rhin.** Para N=H+14 los exponentes de 2 y 3 pertenecen a [0,N]. El [resultado de Rhin, p. 160, (7)](https://doi.org/10.1007/978-1-4757-4267-1_11), [cotejado en el laboratorio](../cst20260930/revision_rozier_20261016/REVISION.md), aplicado a las diferencias de exponentes da ln(B/A)≥N^(−14) si la máxima diferencia absoluta es al menos dos. Para altura uno B/A≥3/2. Como ln z≤z−1, sirve D=N^14. La cota externa entra únicamente en esta segunda vía. Lean recibe la hipótesis entera `Separados` en [separar y justo](MargenSeparacion.lean).

Para cada x fijo, D·2^(m+k)X_7<3^m se cumple para todo m suficientemente grande si 0≤k≤αm con cualquier α fijo menor que log₂(3/2). El factor exponencial (2^(1+α)/3)^m vence al polinomio. Vale uniformemente en v≥1. Con k=0, trasladar de vuelta el equilibrio al origen da **F(x,m,C)>m para todo m suficientemente grande cuando x nunca tiene equilibrio**. Ninguna hipótesis de llegada entra en esta afirmación.

## Qué se ve en el origen si sobran pocos pasos

Para cada d permitido, al tiempo m usamos exclusivamente las dos órbitas del origen.

    a=Tᵐ(x),    b=Tᵐ(X_d),    p=sₘ(x),    q=sₘ(X_d)+2d.

Después de m pasos el vecino y su candidato están en A=a+3^p v y B=b+3^q v. Llamemos alineación en k a

    Tᵏ(A)=Tᵏ(B),     sₖ(A)+p=sₖ(B)+q.

Bajo la separación anterior, un encuentro hasta m+k equivale a esa alineación para algún d. La alineación basta siempre. [MargenEstados](MargenEstados.lean).

**Criterio de margen acotado.** Para un x fijo, F(x,m,C)≤m+O(1) para todos los m suficientemente grandes si y sólo si existe K fijo tal que para cada m suficientemente grande alguna de las siete parejas satisface

    |p−q|≤K,    |3^g a−b|≤3^K,    g=q−p,

donde se intercambian (a,p) y (b,q) antes de aplicar la segunda desigualdad si q<p. Se puede cambiar de d con m. La misma equivalencia vale si se pide una sucesión no acotada de profundidades en ambos lados. Las constantes se pueden usar para todos los C impares.

- Si sobran k pasos, u=sₖ(A), w=sₖ(B) cumplen u+p=w+q. La [cota del producto](PrefijoOnce.lean) sitúa 2^k Tᵏ(A) entre 3^u A y 3^u A+3^k, y da lo mismo para B. Al cancelar el incremento común resulta |3^u a−3^w b|≤3^k. Dividir por 3^w da lo pedido si p≤q.
- Recíprocamente, se puede elegir u=g, w=0 en el orden indicado. La distancia ajustada más 3^g es a lo sumo 2·3^K≤2^(2K+1). [Dirigir](DirigirOnce.lean) aplicado con pendiente impar 3^p C da una reunión en a lo sumo 4g+6(2K+1)+4≤16K+10 pasos adicionales. Esta dirección es enteramente aritmética.

El criterio da información de las órbitas del origen aunque no conozcamos su destino. La distancia acotada por sí sola no ha demostrado que x se reúna con un candidato.

## Cómo se certifica el mínimo

1. La alineación en k sólo depende de v módulo 2^k. Sumar un múltiplo del módulo preserva los dos pesos y suma lo mismo a las posiciones finales. Se puede cancelar el incremento en sentido inverso. Todo residuo se alcanza con v=Ct positivo ya que C es impar. [MargenPeriodo](MargenPeriodo.lean) y [MargenIndice](MargenIndice.lean).
2. La [búsqueda binaria](MargenOptimo.lean) abre v=z+2w con z=0,1. Tras un paso, el nuevo término independiente es T(a+3^p z) y p aumenta en la paridad de a+3^p z. Se procede igual en la otra rama. Hay una cota útil con constante óptima

       0 ≤ 6(2^k Tᵏ(n)−3^u n) ≤ 2^k 3^u,    u=sₖ(n).

   Se demuestra por inducción en k, separando el primer bit. Hay igualdad superior para k=1 y n impar. Al cancelar los incrementos de las ramas resulta necesario que |p−q|≤k y

       −2^k 3^p ≤ 6(3^p b−3^q a) ≤ 2^k 3^q.

   La prueba de `exactitud` garantiza que ningún descarte pierde una solución. En k=0 se exige a=b y p=q.
3. [MargenEjemplos](MargenEjemplos.lean) y [MargenIndice](MargenIndice.lean) comprueban que la búsqueda falla en el plazo inmediatamente anterior y tiene éxito en el indicado, para m=148,149 o 872,873. Una vez en el ciclo, dos pasos conservan las posiciones e incrementan ambos pesos en uno. Se reemplaza v por 3v, que permuta los residuos. Por eso bastan dos profundidades por origen.
4. Para los índices, 9^(2^s t)=1+2^(s+3)Q da Y(12+2^s t)=Y(12)+2^(s+57)·27·9^12 Q. El [logaritmo modular](ProgresionesMersenne.lean) elige una clase de t módulo 2^k que reproduce cualquier residuo requerido de Q. Los primeros 54 pasos de Y(j) y R(Y(j)) conducen a Z_(32+2j) y Z_(36+2j). Restar 54 del plazo superior síncrono y sumar 54 a cualquier hipotético par de relojes más cortos prueba la última fila.

## Reproducción y límite

Con Lean 4.32.2, [comprobar_ocho.sh](comprobar_ocho.sh) compila y contrasta salidas. Los teoremas finales `minimo2828`, `minimoY`, `siete`, `uno` y `mersenne` usan únicamente propext, Classical.choice y Quot.sound. En Python se recorren también 896 problemas pequeños sin poda, se prueban testigos directos y se reconstruyen los residuos de los índices mediante potencias modulares. No se materializan los enteros con exponentes gigantes.

La prueba fija un origen y después aumenta m. Cambiar a un índice prescrito en cada profundidad cambia los cuantificadores. El [estudio con t fijo](INDICE_FIJO.md) demuestra una oscilación del coste para cualquier t impar positivo, incluido t=1.
