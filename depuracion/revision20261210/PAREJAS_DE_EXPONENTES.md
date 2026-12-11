# Vicuñas y Cigarras. Los exponentes se reúnen de dos en dos

En la familia m=8ᵇu−5, con u=2ᵃv y v impar positivo, los grupos consecutivos de exponentes se emparejan **en todo representante**, a más tardar en el paso 3b+a+2 del atajo. Con b≥24 sucede estrictamente antes del descenso de m para cualquier a. Sea ρ la paridad del entero e que satisface

    3^(3b−e+a) v ≡ 1 (mod 4).

En los exponentes físicos 3≤e≤3b, cada par completo {e,e+1} con e≡ρ módulo dos llega entonces al mismo sitio con el mismo peso. Si un miembro visita en forma equilibrada antes del descenso, el otro también. En densidad en u a b fijo esto vale para las visitas con cualquier reloj, por la reducción a encuentros equilibrados. Así, entre los [extremos visitantes](INTERVALO_DE_VISITANTES.md) los huecos internos ocurren en bloques de longitud par, salvo un eventual corte en los límites del rango. La probabilidad de que el **número total de exponentes visitantes sea impar** es ≤C exp(−cb) para constantes absolutas.

Un paso después del emparejamiento los dos grupos dobles consecutivos forman exactamente una de las dos parejas triangulares de Cerdá. Un solo bit de v determina la misma familia triangular para **todas** las fronteras entre pares.

## Identidad física y garantía de altura

En el corte t=3b el sitio del grupo e es 3^(3b−e)u−1 con peso 3b−e. Los primeros a pasos adicionales son impares en todos ellos y llevan al sitio 3^(3b−e+a)v−1, que es par. En el paso siguiente todos dividen. Para el e de la congruencia, el sitio anterior del grupo e era 0 módulo cuatro y el de e+1 era 2 módulo cuatro. En el paso a+2 el primero vuelve a dividir y el segundo sale de impar. Ambos llegan a

    Zₑ=(3^(3b−e+a)v−1)/4

con peso total 3b−e+a. Los índices de comienzo alternan porque 3≡−1 módulo cuatro. Hasta a+1 todos los incrementos de peso eran comunes y ningún par de índices distintos podía haberse fundido. Justo en a+2 las fronteras que no se funden conservan un salto de peso de dos. En la extensión estacionaria a todos los índices, el tramo central a cualquier h≥1 por tanto tiene longitud **uno o par**, y su probabilidad de ser uno es exactamente 2^(1−h), por la distribución de a.

La pendiente también garantiza tiempo para el emparejamiento. Si a=3s+r, 0≤r≤2, el candidato pertenece a la progresión de b+s bloques impar–impar–par. Todos los prefijos en esos bloques tienen pendiente ≥1; el mínimo hasta completar los otros r+2 pasos es al menos (9/8)^(b+s)/16>1 para b≥24. Durante los primeros bloques también se tiene altura física ≥m. En consecuencia D>3b+a+2. En el rango finito sólo los dos exponentes de borde pueden quedar sin compañero. Para que cambien la paridad del conteo debe visitar e=3 o e=3b; sus distancias a b son b−3 y 2b. La [cola uniforme del radio](RADIO_DE_EXPONENTES.md) da el error exponencial.

## La reducción a los triángulos de Cerdá

Dos comienzos sucesivos de pares son e y e−2. Se cumple Zₑ₋₂=9 Zₑ+2 y los pesos llevan exactamente dos de diferencia. El valor de Zₑ módulo dos no cambia al avanzar dos exponentes, pues 9≡1 módulo ocho. Si los sitios son pares, el paso siguiente deja el estado (X,9X+1); si son impares, deja (X,9X−1). El peso superior sigue llevando dos de ventaja. Condicionar a a, a la paridad de comienzo y al signo fija v módulo ocho; el nuevo sitio X, al prolongar esa clase, tiene coeficiente impar sobre los bits libres. Así las leyes posteriores de cada par de grupos dobles son exactamente las de [Cigarras en los dos triángulos](../revision20261209/RELOJES_TRIANGULOS.md). El exponente a y la parte impar v se refieren a la semilla del candidato; el signo se decide por los grupos, incluso si el candidato aún no se ha unido a ellos.

Sea Sₕ la longitud del tramo de exponentes consecutivos que contiene el centro, a plazo determinista h contado desde t en la partición estacionaria. Fije a, la paridad de comienzo y el signo, y ponga n=h−a−3≥0. Al desplazar el índice en dos se conserva la ley condicionada, pues multiplicar v por nueve conserva v módulo ocho. Medida en unidades de pares, la longitud del tramo es Sₕ/2. Por la [identidad entre inverso de longitud y frecuencia de fronteras](POSICION_EN_EL_INTERVALO.md), ahora sobre los índices de los pares,

    E[1/Sₕ | a, paridad de comienzo, signo ±] = p_(2,±1)(n)/2.

Por el certificado de los relojes triangulares, para **todo** n≥5 la media condicional con signo menos supera a la de signo más en más de 1/(2000√n); para n=0,…,4 coinciden. Si se usa además el equivalente de Leen, al multiplicar la diferencia por √n se obtiene el límite Δ/√π, donde Δ es la diferencia de las medias de salidas de los dos triángulos. Esta identidad se refiere al recíproco del tramo estacionario a plazo fijo. Transferir un momento inverso al intervalo completo observado al descenso requiere controlar las longitudes pequeñas; la aproximación de los extremos a escala √b no proporciona ese control.

[Cotejo de los pares, la altura y las dos leyes condicionales](cotejar_parejas_exponentes.py) · [Lemas Lean](CigarrasOrdenCola.lean) · [Evidencia](evidencia_parejas_exponentes.txt). La sincronización entera es determinista. Los límites sobre todas las visitas y el conteo de longitudes usan la ley indicada.
