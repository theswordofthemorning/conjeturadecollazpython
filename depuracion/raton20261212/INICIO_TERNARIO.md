# Qué empieza una reunión dentro de una fila

[La construcción inicial de 726](FAMILIA_726.md) · [Versión en Lean](InicioTernario.lean) · [Clasificador](clases_inicio.py) · [Las 96 filas](evidencia_clases_inicio.txt) · [Extensión explícita](FAMILIAS_EXPLICITAS.md) · [Densidad](MASA_COMIENZOS.md)

**Se puede proteger el comienzo sin invertir el árbol.** Para la fila 27 se habían usado dos búsquedas de 200517 y 267318 nodos en una clase inicial. Una desigualdad válida en las 96 filas las sustituye para ese fin. También se puede decidir exactamente qué comienzos admiten un anticipo a presupuesto fijo.

## La desigualdad

Usamos T(n)=n/2 en pares y (3n+1)/2 en impares positivos. Sⱼ cuenta salidas impares en j pasos desde el de índice cero. Para 1≤r≤96, F(k)=r+96k, k≥0, poner

    p=T⁵(r),     g=1+S₅(r),     q=3ᵍ,     P=T⁵(F(k))=p+qk.

La última igualdad se debe a las cinco paridades fijas. En las 96 filas, 1≤p≤q, incluyendo p=q=3 en la 96. Sea k>0 múltiplo de 3ᴬ con A≥0. Supongamos que P comienza por v salidas impares, es decir, 2ᵛ divide P+1. Si P′=p+ql con 0≤l<k llega en j pasos al mismo sitio que P en v, entonces

    Sⱼ(P′) > A+v.                                              (1)

Los relojes aquí cuentan **después del paso cinco**. La hipótesis admite v=0. Por ejemplo, si k es múltiplo de 3⁶⁵ en la fila 27, ningún menor de esa fila llega a P en hasta 65 pasos desde su quinto sitio. Es precisamente P≡71 mod 3⁷⁰. Este resultado incluye los representantes más pequeños de la clase.

### Prueba

De hecho basta que 1≤p≤q para una progresión p+qk. Escribimos k=3ᴬc. Cada T cumple T(x)+1≤(3/2)(x+1), con igualdad en la salida impar. Por tanto j>v. Escribir j=h+v, w=Tʰ(P′), t=Sₕ(P′), s=Sᵥ(w). En cualquier recorrido de largo d y peso b se tiene

    3ᵇ(x+1) ≤ 2ᵈ(Tᵈ(x)+1) ≤ 3ᵇx+3ᵈ.                        (2)

Se comprueba por inducción desde las dos fórmulas de T. El lado derecho en los v últimos pasos da 3ˢw≥3ᵛP, pues la trayectoria de P tiene el crecimiento máximo. El izquierdo en el recorrido completo da

    3^(s+t)(P′+1) ≤ 2ʰ3ᵛ(P+1).                               (3)

Si s+t≤A+v, poner z=3^(A+v−s−t)c, entero positivo. Como p>0,

    3ˢw ≥ 3ᵛ(p+q3ᴬc) > 3^(s+t)qz,    de donde    w>3ᵗqz.

Se usa ahora un hecho de orden. Si Tʰ(a)>3^Sₕ(a)·b entonces a>2ʰb. Se prueba por inducción. En el caso par se duplica la desigualdad. En el impar se tiene (3a+1)/2>3·2^(h−1)b, lo que fuerza a>2ʰb por integridad. Así P′>2ʰqz. Como p≤q se deduce l≥2ʰz. Pero l<k, luego

    2ʰz<k    y    3^(s+t)z=3ᵛk,     así que    2ʰ3ᵛ<3^(s+t).

Al sustituir l≥2ʰz en (3) y cancelar el término que contiene q queda 3^(s+t)(p+1)≤2ʰ3ᵛ(p+1), contradicción. Esto prueba (1).

[Lean](InicioTernario.lean) comprueba las desigualdades, el hecho de orden, la conclusión general, las 96 cabeceras y los cambios de reloj. El argumento está emparentado con el [coste de la segunda subida](../revision20261209/SEGUNDA_SUBIDA.md#cuántos-impares-necesita-cualquier-visitante), ahora con el desplazamiento p y la condición de pertenecer a la misma fila.

## Contar desde los números de origen

Supongamos que las primeras u salidas de P son impares. Estudiaremos la ventana 0≤i≤5+u desde m=F(k), con j pasos desde el menor a=F(l). Cuando se mencione la ventana completa exigimos además que Tᵛ(P)≥P hasta v=u+5. Esta condición basta para tratar j<5. Es automática para u≥13 porque (3/2)^(u−4)>32 y cada paso conserva al menos la mitad del valor. También se cumple para los comienzos con los bloques y la cola de la [familia explícita](FAMILIAS_EXPLICITAS.md).

- Si i<5, prolongar la reunión hasta el paso 5 del mayor. Con j≥i, la cita se traduce en T^(j−i)(P′)=P.
- Si i≥5 y j≥5 se obtiene T^(j−5)(P′)=T^(i−5)(P).
- Si j<5 y j≤i, prolongar hasta el paso 5 del menor daría P′=T^(i−j)(P)≥P, imposible.

En todos los casos posibles j>i. La condición de los cinco pasos posteriores sólo hace falta para el último caso. Si 3ᴬ divide k, por (1) nadie con j≤A llega a la ventana. En la prueba de 726 se usan A=65 y u=413.

## Clasificación exacta para un plazo finito

Fijar C≥5, u≥C−5 y la ventana anterior. Para m≥3ᶜ clasificamos todas las reuniones con j≤C. Sólo hay que comparar i<j≤C. Para cada i elegir el menor k₀≥0 que permite las v=max(0,i−5) salidas impares tras el paso cinco. En otras palabras,

    qk₀ ≡ −1−p mod 2ᵛ,       0≤k₀<2ᵛ.

Con k=k₀+2ᵛz, b=Tⁱ(F(k₀)) y S=Sᵢ(F(k₀)), la imagen del mayor es

    b + 2^max(5−i,0)·3^(S+1) z.

Para cada j escribir l=l₀+2^max(0,j−5)t con 0≤l₀<2^max(0,j−5). Sean c=Tʲ(F(l₀)), W=Sⱼ(F(l₀)), e=W−S. La imagen del menor es

    c + 2^max(5−j,0)·3^(W+1) t.

**Tamaño.** Se necesita 3ᵉ>2^(j−i). A igualdad de sitio esta condición también basta para que a<m. En efecto, 2ʲTʲ(a)=3ᵂa+Bⱼ con 0≤Bⱼ≤3ʲ−2ʲ por (2). Al comparar con 2^(j−i) veces el numerador del mayor, el error absoluto entre los aditivos es <3ʲ. La diferencia de los coeficientes enteros es de magnitud ≥1 porque j>i. Su contribución en m≥3ᶜ decide el signo de a−m.

**Clase.** Descartar los casos que no cumplen esa condición. Sea H=2^max(5−j,0)·3^(S+1). Si H no divide c−b tampoco hay cita. En otro caso el test exacto es

    k ≡ k₀ + 2^(i−min(5,j)) · (c−b)/H    mod 3ᵉ.             (4)

La potencia negativa usa el inverso de dos. La fórmula sale de igualar las dos progresiones. El parámetro t resultante es no negativo. En efecto, c está entre uno y el paso 2^max(5−j,0)·3^(W+1) de su progresión. Para verlo, se parte de F(l₀)≤96·2^max(0,j−5) y se aplica el hecho de orden de arriba en sentido contrapuesto, tomando como b el paso dividido por 3ᵂ. Un t negativo daría sitio no positivo. La fórmula incluye j<5, cuando también se debe exigir la congruencia binaria en H.

El exponente e no supera C. Así se decide toda la ventana con k módulo 3ᶜ una vez impuestas las paridades de partida. Las clases con el mismo prefijo ternario pueden solaparse. La unión se cuenta reteniendo primero los exponentes más cortos. La clase cero siempre queda fuera por (1).

## Un enlace afín por fila

El primer testigo de cada fila da una fórmula que ya vale desde el primer parámetro, independientemente de que se imponga o no una subida larga. Un ejemplo es

    T(190299+209952t) = T¹²(178203+196608t) = 285449+314928t,     t≥0.

Los dos números están en la fila 27 y el segundo es estrictamente menor. En la fila 7 se tiene T⁴(1255+1536t)=2119+2592t. La tabla da en las cuatro últimas columnas los dos inicios y sus dos incrementos para cada fila. En las 96, el mayor necesita a lo sumo seis pasos y el menor a lo sumo 17 en estas fórmulas. El 17 es necesario para la fila 81 si exigimos que la reunión sea posible durante las subidas anteriores tan largas como se quiera. No se optimiza frente a otras elecciones de paridades.

Para construir el enlace se toma el menor índice k que resuelve (4) y la congruencia binaria hasta i. Se despeja l. Al incrementar k en 2ᵛ3ᵉ se incrementa l en 2^(v+j−i). La [regla de Lean](EnlacesInicio.lean) verifica que ambos incrementos conservan las paridades necesarias, dan el mismo desplazamiento del sitio de reunión y mantienen el orden estricto. El [generador](clases_inicio.py) produce los 96 teoremas concretos, comprobados con el núcleo de Lean 4.32.2. La búsqueda del mínimo j por fila y el recuento de residuos se verifican en Python.

## Cuentas y controles

Para C=17 la fila 27 permite anticipar una cita en 787563 de las 129140163 clases de k. Las 128352600 restantes están protegidas en la ventana. El menor j que puede intervenir en esa fila es 12. Hay una cita en i=1, j=12 para k≡1982 mod 2187. Para la fila 7, en cambio, ya se da i=0, j=4 con k≡22 mod 27. El primer plazo que admite algún anticipo en cada una de las 96 filas es 17. Se trata de existencia de una subclase distinta para cada fila.

El [cálculo de la tabla](clases_inicio.py) contrasta en las 96 filas la unión comprimida con todos los residuos para C=6. En cinco filas invierte físicamente desde los sitios para las 729 clases. Con C=17 comprueba también representantes favorables y protegidos de todas las filas. La [evidencia](evidencia_clases_inicio.txt) incluye los recuentos y el primer testigo por fila. Las identidades del clasificador y su recuento se justifican por escrito. El paso de (1) a la fila está en Lean.

```sh
lean -o "$LEAN_PATH/UnPasoMas.olean" UnPasoMas.lean
lean InicioTernario.lean
lean -o "$LEAN_PATH/EnlacesInicio.olean" EnlacesInicio.lean
python3 -B clases_inicio.py --tope 17 --exhaustivo 6 --lean "$LEAN_PATH/Enlaces.lean"
lean "$LEAN_PATH/Enlaces.lean"
```

Usar los módulos del [mapa](MAPA_FAMILIAS.md#reproducción) con Lean 4.32.2.
