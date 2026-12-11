# Vicuñas. Familias prescritas que llegan juntas a potencias de dos y de allí al 1

Dada cualquier lista finita no vacía de progresiones aritméticas positivas Aᵢ y cualquier entero K≥1, existe una progresión infinita de exponentes k tales que **cada** Aᵢ contiene un visitante aᵢ(k)<2ᵏ/K que llega exactamente al sitio 2ᵏ en un reloj hᵢ independiente de k. Desde allí todos llegan al 1 por k divisiones. Las fórmulas de los visitantes son afines en 2ᵏ. Se usa el mapa T con salida impar (3n+1)/2. Los exponentes que da la construcción pueden ser muy grandes.

En los dos restos que quedan en el [criterio de cobertura](COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) hay una familia sencilla. Póngase k=51+162t, t≥0, y x=2ᵏ. Los dos orígenes

    a=(32x−85)/81 ≡ 3 mod 24,     b=(4x−5)/9 ≡ 7 mod 12

cumplen 0<a<b<x/2. Desde a se llega en tres pasos a b y en otros dos a x. En k=51, x=2 251 799 813 685 248, a=889 599 926 394 171 y b=1 000 799 917 193 443. La palabra completa es OOEOO. Al incrementar x en 243u se incrementan a y b en 96u y 108u, que conservan las clases y los cinco pasos. Como 2¹⁶²≡1 mod 243, esto verifica las fórmulas para toda la progresión de exponentes. Se alcanza el 1 exactamente en k+5 y k+2 pasos, pues ni 1 ni 2 pueden visitar un 2ᵏ tan grande en el futuro.

## Preparar una clase que seguirá conteniendo potencias de dos

Sea Q el mínimo común múltiplo de las partes coprimas con seis de los módulos de Aᵢ. Sea N el orden de 2 módulo Q, con N=1 para Q=1. Fijemos C=1+v₃(N), k₀=3^(C−1) e iniciemos la progresión de sitios x por

    x ≡ 2^k₀ mod Q,       x ≡ −1 mod 3^C.

Aplíquese el [cruce entre progresiones](CRUCES_ENTRE_PROGRESIONES.md) para cada Aᵢ, manteniendo x como sitio unitario en j=0. En el paso modular de esa construcción, el incremento en x ya es divisible por la parte coprima con seis del módulo de cada visitante. Por tanto cada refinamiento sólo fija más cifras ternarias de x. Las paridades prescritas al visitante se imponen mediante la palabra inversa. Así se llega a una clase de x módulo Q·3ᴸ, con L≥C, de idéntico resto módulo Q y aún congruente con −1 módulo 3^C. En cada x suficientemente grande de esa clase funcionan simultáneamente todos los visitantes.

Sea e el logaritmo discreto del resto final de x en base 2 módulo 3ᴸ. Existe porque 2 genera todo el grupo de unidades. Por reducción módulo 3^C, e≡3^(C−1) mod 2·3^(C−1), ya que −1 es la potencia de orden dos. Las exigencias para que x=2ᵏ son

    k ≡ k₀ mod N,       k ≡ e mod 2·3^(L−1).

El máximo común divisor de ambos módulos divide 2·3^(C−1). El teorema chino da una progresión entera de exponentes de período mcm(N,2·3^(L−1)). Se omiten los primeros hasta superar el umbral físico de todas las rectas de origen. La prueba permite elegir más separación para obtener orígenes distintos aunque se repita una clase.

## Qué garantiza para las intersecciones

En particular toda progresión positiva contiene infinitos enteros certificadamente convergentes. Aplicando este último hecho a la progresión de **destinos** construida en la ficha de los cruces, cualquiera que sea la progresión de partida de esos destinos, hay infinitas reuniones de las familias prescritas en las que convergen tanto los destinos como sus visitantes. En la construcción principal de esta ficha la reunión se puede situar directamente en la potencia de dos. Los exponentes dispuestos en una progresión parametrizan ejemplos, y los demás miembros de cada Aᵢ siguen sujetos al problema de cobertura individual.

El [programa](cotejar_citas_en_potencias_de_dos.py) levanta el logaritmo cifra por cifra, resuelve el teorema chino no coprimo, comprueba el período y verifica dos exponentes de cada lista. La [salida](evidencia_citas_en_potencias_de_dos.txt) distingue la verificación modular de las iteraciones físicas que entran en el presupuesto de dos millones de bits. Incluye el caso Q=35 con orden 12, en el que ambos módulos del exponente comparten el factor tres. La prueba de existencia es escrita. El orden de 2 se demuestra en la [ficha de las ventanas](VENTANAS_SIN_MENORES.md).
