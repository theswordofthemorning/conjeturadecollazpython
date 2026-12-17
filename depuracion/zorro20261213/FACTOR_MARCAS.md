# Ratón, Leonas, Cigarras y Vicuñas · El factor de primera marca

17 de diciembre de 2026 · C184, B175 y A174 · [Mínimos bajo un techo creciente](MINIMOS_ESCALA.md) · [Evidencia](evidencia_factor_marcas.txt)

Con la [notación de la ley de escala](MINIMOS_ESCALA.md), sea P* la ley de bits independientes con probabilidad 3/4 de uno, gⱼ=3^(rⱼ)/2ʲ la ganancia de los primeros j bits y Zⱼ el residuo módulo 27 determinado por los bits posteriores a j. Si f_b(z)=(3ᵇz+b)/2 módulo 27, se cumple Zⱼ=f_{bⱼ₊₁}(Zⱼ₊₁). El factor que multiplica a c en la constante de los mínimos es

    κ = (8/9) E* [1_{Z₀=20}(1−sup_{j≥1: Zⱼ=20} 1/gⱼ)₊].

**0,048361940404752 ≤ κ ≤ 0,048361940404760.** La factorización siguiente es una prueba escrita y el encierro procede de un cálculo finito con enteros y fracciones. No se ha usado Lean en esta parte. El resultado deja por determinar el valor de c.

## Dos probabilidades

- Sea Aₙ la probabilidad bajo P* de que Z₀=20 y que cada visita a 20 en 1≤i≤n tenga gᵢ>1.
- Partir ahora de Y₀=20 y elegir bits justos independientes. Poner Yᵢ=f_{bᵢ}(Yᵢ₋₁). Sea Bₙ la probabilidad de que cada regreso a 20 en 1≤i≤n tenga gᵢ<1 con las ganancias de estos bits.

Las dos sucesiones decrecen en sentido amplio. Escribir A y B para sus límites. Entonces κ=(8/9)AB.

Para verlo, definir

    Sₙ = E* máx_{0≤j≤n} 1_{Zⱼ=20}/gⱼ.

El máximo restringido a 1≤j≤n tiene esperanza Sₙ₋₁ porque el factor 1/g₁ tiene media uno y los datos restantes usan solo el futuro a partir de la segunda letra. Por tanto Sₙ−Sₙ₋₁ tiende a 9κ/8 por convergencia acotada aplicada al incremento positivo de incorporar j=0. En particular Sₙ/(n+1) tiende al mismo límite.

Un máximo positivo tiene una sola fecha, ya que dos ganancias a fechas distintas no coinciden. Para que gane j, el residuo Zⱼ debe ser 20. A la derecha, cada nueva visita requiere gᵢ/gⱼ>1. A la izquierda, cada visita anterior requiere gⱼ/gᵢ<1. El trozo derecho junto con Zⱼ depende solo de los bits posteriores a j y aporta Aₙ₋ⱼ. El factor 1/gⱼ cambia las probabilidades 1/4,3/4 de las primeras j letras en 1/2,1/2. Al leer estas letras hacia atrás desde 20 se obtiene exactamente la condición de Bⱼ. Así

    Sₙ = Σ_{j=0}^n Bⱼ Aₙ₋ⱼ.

Dividiendo por n+1 y apartando un número fijo de términos en cada extremo, el límite es AB.

## Cálculo del residuo estacionario

Sea πₗ la distribución de Z₀ módulo 3ˡ bajo P*, con π₀ concentrada en cero. Hasta el primer uno transcurren e≥1 pasos con probabilidad 3/4ᵉ, incluida la última entrada. Si el resto aporta z de ley πₗ₋₁, entonces el residuo de nivel l es (3z+1)/2ᵉ. Para l=1,2,3 basta agrupar e por su clase módulo d=2·3^(l−1), pues 2^d≡1 módulo 3ˡ. Los pesos agrupados para 1≤e≤d son 3·4^(d−e)/(4^d−1).

Se obtiene π₃(20)=460745728/3272356035. El control verifica también la invariancia de π₃ bajo la mezcla de f₀ y f₁. Esta ley estacionaria procede de los bits con probabilidad 3/4 de uno. La ley Haar del cálculo de c asigna 1/27 a cada residuo.

## Dos tablas finitas

Indexar por residuo z y peso w. En la primera tabla guardar la masa de los prefijos permitidos de longitud j condicionada al residuo final Zⱼ=z, multiplicada por 4ʲ. Se inicializa con una unidad en (20,0). La nueva celda (z,w) recibe la suma de la anterior (f₀(z),w) y tres veces la anterior (f₁(z),w−1). Si z=20 se anula cuando 3^w≤2^(j+1). Se entiende como cero todo índice de peso imposible. Promediar en z con π₃, sumar en w y dividir por 4^(j+1) da Aⱼ₊₁.

La segunda tabla parte de la misma unidad. Cada celda (z,w) envía su contenido a (f₀(z),w) y (f₁(z),w+1). Al llegar a 20 se descartan los pesos con 3^w≥2^(j+1). Dividir el total por 2^(j+1) da Bⱼ₊₁.

Bajo P*, E* gⱼ^(−1/2)=ρ^j. Bajo bits justos, E gⱼ^(1/2)=ρ^j con el mismo ρ=(1+√3)/(2√2)<483/500. Una violación posterior a n en cualquiera de las dos tablas tiene probabilidad a lo sumo

    eₙ=(483/500)^(n+1)/(1−483/500).

Por tanto (8/9)(Aₙ−eₙ)₊(Bₙ−eₙ)₊≤κ≤(8/9)AₙBₙ. En particular el extremo inferior positivo de la cuenta prueba κ>0.

## Verificación

    python3 -B control_factor_marcas.py --profundidad 1024 --directo-hasta 12 --cifras 15

El [programa](control_factor_marcas.py) comprueba hasta n=12 la identidad de convolución frente a la enumeración de todas las palabras y los residuos finales. También contrasta el incremento de Sₙ con la contribución de la fecha cero. En n=1024 aplica la cota geométrica y redondea hacia afuera. La [evidencia](evidencia_factor_marcas.txt) conserva los extremos enteros tras multiplicar por 10^15.
