# Ratón y Leonas · El umbral exacto de la terna de 29

15 de diciembre de 2026 · [C05 y B04](TANDAS.md) · [Primer corte](CORTE_EXACTO.md) · [Evidencia](evidencia_umbral35.txt)

**Una sola desigualdad decide si la fórmula directa ya alcanza a la terna.** Si hay algún visitante afín al corte de 29, sirve uno de cuatro pasos impares. Si falla su pendiente, la primera visita directa se demora exactamente a+2 pasos. Según el peso inicial, el cambio ocurre al llegar a una racha de 22, 25, 27, 30, 33 o 35 impares. El umbral uniforme baja de 109 a 35 y es óptimo.

## Enunciado y alcance

Para positivos usamos T par x/2 e impar (3x+1)/2, sin detener el reloj en 1. El peso cuenta las entradas impares antes del corte. Sea n≥5 en una de las [6800 clases](QuinceMenos.lean) módulo 589824. Se pide

    X=T¹⁶(n)+1=2ˢq,    3^(s−9)q=288248217+2²⁹t,    s≥9, t≥0.
    w=peso₁₆(n),    p=w+2,    A=2567997+3¹⁴t,    a=v₂(A),    h₀=16+s+29.

En [la regla directa F](CORTE_EXACTO.md#familia-y-resultado) se pide que en toda la progresión n+9·2ʰb, b≥0, el visitante menor sea afín en b y tenga un reloj propio fijo. Al excluir permitimos incluso constante cero. La construcción da un positivo.

| Peso w | Padres | Umbral S | Pares de frontera desde S | Cruces tras usar la pendiente |
|---:|---:|---:|---:|---:|
| 11 | 2625 | 35 | 146 | 383 250 |
| 12 | 2465 | 33 | 308 | 377 145 |
| 13 | 1250 | 30 | 976 | 291 250 |
| 14 | 385 | 27 | 3257 | 140 525 |
| 15 | 70 | 25 | 7539 | 27 580 |
| 16 | 5 | 22 | 26 033 | 3695 |

Para **cada** padre y cada s hay una progresión completa, como se deduce de [la construcción](CORTE_EXACTO.md#familia-y-resultado). En ella se cumple

    F en h₀  ⇔  16·3^(p+s+2) ≤ 9·2^(45+s)  ⇔  s<S.
    Para s≥S, F en h  ⇔  h≥h₀+a+2.

En s<S puede haber fórmulas aún anteriores. Para s≥S rige la [misma ley de espera](CORTE_EXACTO.md#distribución-de-la-espera) de media tres y sin máximo. En todos los casos hay reducción a un menor. Quedan abiertas la primera reunión individual y la llegada a 1.

El argumento combina prueba escrita y agotamiento finito exacto con dos controles. Lean 4.32.2 comprueba [la suficiencia desde 9 y el mínimo desde 109](CorteExacto.lean), la [obstrucción de la rama inicial](RamaFinal.lean), [la visita de cuatro pasos y los umbrales de su pendiente](CuatroDirecta.lean) y el [borde 34](BordeTreintaCuatro.lean). La exclusión de otros visitantes en S≤s<109 se desarrolla aquí.

## Un visitante que decide todos los pesos

En h₀ el sitio aumentado del centro es 3A=81(95111+3¹¹t). Tomar

    m=16(95111+3¹¹t)−1,    B=16·3^(p+s+2),    M=9·2^(45+s).

Los cuatro primeros pasos de m son impares y lo llevan a ese mismo sitio. Al sumar Mb al origen basta sumar Bb al visitante. La razón B/M se multiplica por 3/2 al subir s en uno. [Dos desigualdades por fila](CuatroDirecta.lean) dan B/M≤99/100 en S−1 y B/M>1 en S. La primera deja margen para comprobar también m<n.

En efecto, 2²⁹(m+1)=16(3^(s+2)q+22414333) y 16·22414333<2²⁹. Por [la cota de los pares](RigidezDemora.lean), 2¹⁶X≤3ʷ(n+2^(16−w))≤3ʷ(n+32). Combinando se obtiene m≤(B/M)(n+32). Como m≥1521775, si s<S se tiene m<n. Esto da el lado constructivo en toda la progresión.

## La inversión conserva el origen y su pendiente

En adelante s≥S. Fijar 0≤L≤a y h=h₀+L. Escribir Z para el sitio del centro en h y P para su peso más dos. Según [la tabla de la terna](CORTE_EXACTO.md#cómo-se-reúnen-las-ramas), en h₀ el sitio aumentado en uno es 3A. En cada paso impar siguiente la coordenada aumentada se multiplica por 3/2. Por tanto

    P=p+s+6+L,    N=2^(29+L),    C=1815560973,
    N(Z+1)=3^(s+6+L)q+3ᴸC.

Si hay F, por [la identidad de pendientes](RAMA_IMPAR.md#qué-obliga-una-sola-familia-afín) llega a Z un m<n de reloj j y peso v con v≤P y 2ʲ3^(P−v)≤9·2ʰ. Para L>0, si el último paso del visitante es impar se recupera el único predecesor impar, el del centro. Disminuyen en uno L, j, v, P y h. El mismo m sigue siendo admisible. Repetir hasta L=0, un reloj cero o una última entrada par. El reloj cero es imposible porque 3ᴾ/(9·2ʰ)=(B/M)(3/2)^(4+L)>1.

Desde ese punto deshacer e entradas pares y f impares. El sitio actual y satisface

    N(y+1)=2^(e+f)3^(s+6+L−f)q+D.

Se comienza con D=3ᴸC. Deshacer un par sustituye D por 2D−N. Mientras f<s+6+L, deshacer un impar exige 3∣D y sustituye D por 2D/3. Para L>0 se exige primero un par. Se detiene una rama real cuando D=0 o cuando f=s+6+L. Se examinan esos dos casos por separado.

Si el reloj del visitante se agota en este nodo, g=P−f≥0 cumple

    2ᵉ(3/2)ᵍ ≤ 9·2^(39−p) ≤ 9·2²⁶.

En particular e≤29 a lo largo de cualquier visita admisible. Si G(e) es el mayor g permitido por la segunda cota, se necesita s≤f−L−19+G(e). Se obtiene G(0)=49 por comparación de potencias enteras. Para hacer la exclusión más precisa por peso, dividir el coste exacto del nodo por el presupuesto. Resulta

    (B/M)·2ᵉ·(3/2)^(4+L−f).

Como B/M>1, basta 3(f−L)−5e≤12 para que el nodo sea demasiado caro. En efecto, (3/2)⁵=243/32<2³. Este contraste evita redondear las pendientes.

## Qué se puede descartar de una vez

El [árbol de las constantes](inversas_35_20261215.jsonl) se prolonga formalmente mientras D≠0 y e≤29, incluso más allá de donde para una rama real. Se conservan todas las posibles fronteras f=s+6+L. Cada fila da L, nodos, los dos primeros máximos de la tabla, pares (e,f) con D=0, un testigo (e,f,D) del primer máximo y el máximo de 3(f−L)−5e. Los máximos excluyen D=0.

| Espera L | Nodos | Máximo de f−L−19+G(e) | Máximo de f−L−6 | Máximo de 3(f−L)−5e | Ceros |
|---|---:|---:|---:|---:|---|
| 0 | 1 940 578 | 34 | 44 | 12 | (23,6) y (24,5) |
| 1 a 32 | 6 167 282 | 28 | 28 | −8 | Ninguno |

Para **L≥33**, tras el primer par el sitio aumentado vale −1 módulo 3ᴸ. Usar −1 como referencia y aplicar x↦2x−1 o, si 3∣x, x↦2x/3. Tras f impares la congruencia persiste módulo 3^(L−f). En 192 488 nodos con hasta 28 pares adicionales aparecen como máximo 32 impares. La referencia decide por tanto todas las divisiones antes de perder la congruencia. Se cumple f<L y el coste excede el presupuesto.

Para **D=0**, los dos casos tienen L=0 y e+f=29. Deshacer los 29 pasos deja como sitio aumentado 3ˢq o 3^(s+1)q y como exponente p+s o p+s+1 respectivamente. La pendiente se divide por 2²⁹ y queda el presupuesto de la rama de 16+s. Por [su cierre](RAMA_IMPAR.md#prueba-del-paso-sin-límite-de-profundidad) en el primer caso el visitante debe ser n y en el segundo no existe.

## Cuando se consumen todos los factores comunes

Sólo falta f=s+6+L para s de 22 a 44. La [frontera](frontera_35_20261215.jsonl) reúne por s los pares (e,δ) con δ=D/N. Todos tienen 18≤e≤29 y δ entero. Sustituyendo f en la identidad de inversión, el sitio y el coste de los i pasos restantes del visitante, de peso v, satisfacen

    y+1=2^(e−23)X+δ,    v≤p,    2ⁱ3^(p−v)≤9·2^(39−e).

Al desaparecer L de las dos expresiones, se pueden reunir las fronteras de las distintas esperas. De i≥v se deduce e+p≤42. Para cada peso se cruzan los padres de ese peso con los pares de s≥S que conservan esta desigualdad. En total quedan 1 223 445 cruces.

Para cualquier n=r+589824b se tiene X=T¹⁶(r)+1+3ᵖb. Si e<23, la potencia negativa de dos se lee por inversión módulo 3ᵖ. La posibilidad de una secuencia de inversiones con hasta p impares depende sólo del residuo, pues cada inversión impar consume un factor tres. El primer control usa un representante positivo de y módulo 3ᵖ.

Ningún cruce admite la visita, incluso prescindiendo de m<n. Un control recorre las inversas de cada objetivo. El otro construye las imágenes aumentadas módulo 3ᵛ de todas las palabras de paridad con peso v y reloj i admisibles. Se parte de 0 módulo 1. Al añadir un par se aplica (x+1)/2 y al añadir un impar, 3x/2 con un factor tres más en el módulo. Para estos cruces i−v≤42−p−e≤6. El control coteja también con todos los orígenes módulo 2ⁱ hasta i=11. Ninguno de los residuos necesarios aparece en los cruces.

En L=a la entrada del centro es par y vale 2 módulo 3. La siguiente vale 1 módulo 3 y sólo recibe un último paso par. Un reloj cero vuelve a ser imposible porque (B/M)(3/2)^(4+a)>2. [Retroceder esa mitad](MinimoDirecto.lean) devolvería la visita ya excluida. La persistencia de F descarta todos los plazos anteriores. [La terna](CorteExacto.lean) alcanza el siguiente.

## Por qué no se puede bajar a 34

En la clase 91 tomar los parámetros siguientes.

    n=4795352939260536429477979     M=9·2⁷⁹=5440166188265831286177792
    m=3374969666961338171995519     B=16·3⁴⁹=3828789267689880473441328
    s=34,    t=1190737659599562147,    a=3.

T⁷⁹(n)=T⁴(m)=17085783938991774495727319 con pesos 51 y 4. Como 0<m<n y 0<B<M, para todo b≥0 el visitante m+Bb sirve en n+Mb a tiempo 79. La fecha propuesta sería 84 en el representante. El [testigo en Lean](BordeTreintaCuatro.lean) usa sólo propext y Quot.sound. Este ejemplo descarta extender la cota uniforme a 34. Se ha encontrado un encuentro con un menor.

## Reproducción

Desde esta carpeta, con los módulos de [CorteExacto](CORTE_EXACTO.md#reproducción) ya disponibles, ejecutar lo siguiente. La segunda lectura construye un entero de la clase 91 para cada L entre 0 y 32 con s=90 y a=L. Calcula el sitio mediante T desde ese origen. De ese modo se controla también el factor 2ᴸ del denominador.

```bash
lean CuatroDirecta.lean
lean BordeTreintaCuatro.lean
tmp=$(mktemp -d)
printf 'import QuinceMenos\n#eval QuinceMenos.pendientes\n' > "$tmp/Lista.lean"
lean "$tmp/Lista.lean" > "$tmp/pendientes.txt"
python3 -B control_umbral35.py --salida "$tmp"
python3 -B verificar_umbral35.py --directorio "$tmp" --pendientes "$tmp/pendientes.txt"
cmp "$tmp/inversas_35_20261215.jsonl" inversas_35_20261215.jsonl
cmp "$tmp/frontera_35_20261215.jsonl" frontera_35_20261215.jsonl
```
