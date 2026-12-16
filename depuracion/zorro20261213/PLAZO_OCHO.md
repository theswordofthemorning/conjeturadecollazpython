# Ratón, Leonas, Cigarras y Vicuñas · Una entrada tras la barrera de acceso

16 de diciembre de 2026 · [Otra plantilla](ENTRADA_OCHENTA.md) · [Entrada por 8](EntradaOcho.lean) · [Plazos](PlazoOcho.lean) · [Evidencia](evidencia_entradas.txt)

**Para cada m≥0 hay k arbitrariamente grandes que exigen más de m pasos en al menos un sentido para tocar la primera meta desde x, pero admiten una entrada en ⌈171m/100⌉+12 y el corte de y en a lo sumo ⌈16m/15⌉+14.** Se obtiene el paso de inducción Antes(x) → Bien(k).

T en los positivos divide por dos en pares y envía n a (3n+1)/2 en impares, incluso tras 1. Para k≥0 sean x=9k+2 e y=R(x)=9x+2. Se usan la [inducción y el corte](ENTRADA_OCHENTA.md) y el [coste a la primera meta](COSTE_ACCESO.md#qué-se-cuenta). Los dos costes son el número de aristas de T en sentido directo e inverso antes de tocar y, un z>0 con 12(z+1)≤x o un extremo de una reunión anterior. Pueden intercalarse.

## Una progresión por par de parámetros

Tomar a,r≥0 con 2^(a+2r)≤3^(a+r). Elegir l,v,t naturales por

    27l+7 = 2^(a+4)v,        3^(a+3)v = 1+2^(2+2r)t,       k=3ʳt.

Los dos restos para v tienen módulos coprimos 27 y 2^(2+2r). Los k forman una progresión de paso Q=3^(r+a+6), con ν₃(k)=r. Para p=9l+2 y A=81l+20,

    T^(a+4)(p)=v,         T^(a+4)(A)=3^(a+5)v−1=8+2^(2+2r)·9t,
    T^(a+2r+6)(A)=x.

En p se tiene Tp=2^(a+3)v. En A se usan A+1=3·2^(a+4)v y la racha impar. La [traslación](ENTRADA_OCHENTA.md#construcción) se aplica a 8,4,2 y r vueltas del ciclo. La condición de pendientes da 27·2ᵃv≤4k+1 al usar 3ʳ≤4ʳ. Resultan l<k y 12(v+1)≤x. Bajo Antes(x) la consulta l lleva x a 1. Para Bien(k) basta que y alcance el corte.

## Separar los dos plazos

Poner N=⌈171m/100⌉ y r=1+⌈m log₃ 2⌉. Entonces 2ᵐ≤3^(r−1)<3·2ᵐ y 2^(N+m)≤3ᴺ por 2²⁷¹<3¹⁷¹. Como 3ʳ<9·2ᵐ y 9·2⁶<3⁶, se obtiene 2^(N+6)3ʳ≤3^(N+6). Esto obliga a N+6≥2r, pues (3/2)²<3. Sirve a=N+6−2r.

Sea w=⌈(m+3)/3⌉ y g=⌈w/5⌉+8. Imponer

    x+1=2^(3w)n,        9^(w+1)n ≡ 7 módulo 2ᵍ.

Es un único resto binario para k módulo 2^(3w+g), compatible con la progresión por ser Q impar. La [reserva ternaria](COSTE_ACCESO.md#una-obstrucción-en-cada-franja) impide todo acceso con ambos costes ≤m. Desde y=9(x+1)−7, cada tres pasos el valor aumentado en siete se multiplica por 9/8 mientras sea divisible por ocho. De ahí

    T^(3w)(y)=9^(w+1)n−7,       z=T^(3w+g)(y)≤9(x+1)/256,

pues 9⁵<2¹⁶. Vale 12(z+1)≤x para x≥22 y 3w+g≤⌈16m/15⌉+14. El teorema simultaneo construye los índices con una cota inferior arbitraria, incluido el caso m=0.

## Cuántos índices se recuperan

Hay otra elección de los bits de k que conserva el corte de y antes de h. En la franja 2ʰ≤k<2^(h+1) y con m=⌊h/100⌋, para todo h suficientemente grande **al menos 2^(0,915h) índices** cumplen simultáneamente las siguientes condiciones.

* El origen x nunca baja de x hasta h y no se reúne con Rᵈ(x) en dos relojes de 0 a h para 1≤d≤D=⌊(log₂ h)/4⌋.
* Desde x no hay acceso a la primera meta con hasta h pasos directos y hasta m inversos.
* Se tiene la entrada anterior en N+12 pasos y el corte de y antes de h. Tanto los extremos de la consulta menor como los actuales usan a lo sumo h pasos por extremo para este certificado del paso de inducción.

**Prueba escrita.** Conservar la progresión ternaria, sin imponer ahora las dos condiciones binarias para w y g. Se tiene Q=3^(N+12−r)<2^(1,72m+20) por 3¹⁷¹<2²⁷² y 3ʳ≥3·2ᵐ. Tomar n=⌊0,9828h⌋−20. Caben 2ⁿ parámetros consecutivos en la progresión dentro de la franja. Como 9Q es impar, x recorre todas las palabras de n paridades una vez. Fijar s=⌈0,0104h⌉ impares iniciales y elegir los restantes n−s bits de x independientes con probabilidad p=642/1000 de impar. Cada palabra determina todos los saltos y todas las paridades posteriores.

Sea wᵢ(z) el número de impares entre las i entradas a partir de z. Aplicar el [control de signo](ENTRADA_EXTERNA.md#cómo-conservar-el-signo-en-los-bits-que-faltan) a Jᵢ=wᵢ(x)−2d−wᵢ(Rᵈ(x)). El prefijo supera (4D+1)(2^(3D)−1). El riesgo total de tocar cero desde s hasta n es ≤(3/5)⁵+9/10<1. El nivel ⌊0,03h⌋ cuesta ≤0,66h+O(log h) en la parte determinista del potencial y hay más de 0,97h pasos disponibles. El cuarto momento y la estimación de regreso dejan Jₙ>0,02h para todos los d en una masa acotada por debajo. Así Jₕ>0 pues h−n<0,02h.

Descartando o(1) de masa, wᵢ(x)=s+p(i−s)+O(h^(4/5)) para s≤i≤n y

    0,63465h < wₙ(x) < 0,635h.

En ese tramo log₂(Tⁱ(x)/x)≥s log₂(3/2)−O(h^(4/5)). Hasta h se usa wₙ y 3^62465>2^99000. Ambas cotas dan Tⁱ(x)>(9x+3)(3/2)ᵐ para s≤i≤h. Ninguna meta llega allí en ≤m pasos. Antes de s se aplica la [reserva](COSTE_ACCESO.md#cuántas-cifras-ternarias-hacen-falta) para las ayudas menores. Para y se usa la separación física que se detalla a continuación.

Para d=1 la desigualdad sobre Jₙ da wₙ(y)+2<0,615h. La cota afín da Tⁿ(y)≤19·2^(h−n)·3^(wₙ(y)+2). Como 3^615<2^975 y 0,975+0,0172<1, se llega al corte en n para h grande.

Cada palabra retenida tiene masa 2^(−(0,9724H₂(p)+o(1))h), con H₂ la entropía binaria en bits. Como H₂(p)>0,941 y 0,9724·0,941>0,915, se pueden descartar los ≤D·2^(5h/6) índices con algún visitante de peso menor que h/4 en h. La [separación a dos relojes](CONTINUACION_REAL.md#3-reunión-física-y-recuento) excluiría Jₕ>0 si hubiera reunión en esos plazos. Esto concluye el recuento.

Si 1≤m=o(h), usar n=h−2m−20, s=⌈h^(9/10)⌉+4m y p fijo entre log₃ 2 y log₃ 2+0,01. El exceso inicial absorbe el error y el desfase de 0,02h da el corte de y porque p−0,02<log₃ 2. Se obtiene exponente inferior H₂(p). Al bajar p a log₃ 2, la [cota superior por peso](PREFIJO_IMPAR.md#1-por-qué-no-puede-haber-más) da exponente exacto H₂(log₃ 2) para este conjunto de condiciones. Ninguna de estas cuentas estima por arriba los fallos permanentes.

## Reproducción

Con el directorio de objetos de [Triángulo](TRIANGULO.md#reproducción), [ConsultasCortas](CONSULTAS_CORTAS.md) y [CosteAcceso](COSTE_ACCESO.md#testigo-y-controles) en LEAN_PATH, desde esta carpeta y con D el directorio de salida incluido en LEAN_PATH, ejecutar

    lean --version
    for f in EntradaOchenta EntradaOcho PlazoOcho EntradaDirecta VueltaEntrada MinimoEntrada GrafoAnteriores
    do
        lean -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_plantillas.py --maximo 100 --tope 20 --extras 50 100 200 500 1000

[El control](control_plantillas.py) comprueba dos índices de cada clase simultánea, con enumeración de las preimágenes del primero sólo hasta m=20. El guion en la última columna indica que se omitió esa enumeración. Lean certifica las identidades, la separación de plazos para cada m y las comparaciones enteras. El recuento asintótico usa los resultados escritos de las fichas enlazadas.
