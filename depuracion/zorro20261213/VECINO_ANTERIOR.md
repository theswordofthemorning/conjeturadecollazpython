# Ratón y Leonas · La primera visita una unidad por debajo

15 de diciembre de 2026 · [Separación dos](PARES_SEPARADOS.md) · [Primera ruptura](PRIMERA_RUPTURA.md) · [Controles](evidencia_vecino_anterior.txt) · [Tandas](TANDAS.md)

**El primer corte posible es 32** entre los cortes posteriores a 16 con la palabra separada. Hasta ese corte inclusive hay una sola lectura que permite recibir un visitante en X−1, con X igual al centro. Es IPIIPIIPIIPIIIPI. Se realiza en seis de los 6800 padres. En cada una de esas seis progresiones, añadir cualquier cantidad positiva de impares y luego dos pares da la primera visita directa en el segundo par. En particular, estas progresiones aportan reducciones fuera del corte binario 19 y los ocho niveles a la salida.

La minimalidad combina una deducción escrita y dos verificaciones enteras exhaustivas hasta el corte 32. La construcción de las familias, su exclusión anterior y la fecha de reunión para cualquier longitud posterior están en Lean.

## Sitios que difieren en uno

Se usa T en positivos con x/2 en el par y (3x+1)/2 en el impar. Continuar tras el 1. En H el centro es X=Tᴴ(n), el peso w_H cuenta las entradas impares en [0,H) y p=w_H+2. Se pide m positivo menor que n, Y=Tʲ(m)=X−1, v=wⱼ(m)≤p y 2ʲ·3^(p−v)≤9·2ᴴ. La [visita](MESETA_UNIVERSAL.md#qué-visita-se-admite) se transmite a la progresión de paso 9·2ᴴ.

Si X+1=2ˢq, s≥1, y 3ˢq≡1 módulo 4, el centro lee s impares y dos pares. El visitante empieza con un par. Tras s pasos adicionales, los sitios son 3u−1 y u−1, con u=3^(s−1)q≡3 módulo 4. En dos pasos se encuentran, y ambos caminos han consumido el mismo número de impares en los s+2 pasos. [VecinoAnterior](VecinoAnterior.lean) prueba que esto da F en H+s+2. Es una reducción a un menor. Para concluir la llegada a 1 hace falta justificar también el destino del menor.

## Por qué se puede buscar la primera fecha

En los 6800 padres se exige I en 16 y evitar PP y PIP hasta la fecha de observación. Tomar L=H−16 entre 1 y 16. La [cota de crecimiento](PrimeraRuptura.lean) impide alcanzar X−1 con peso cero. Si la última entrada fue P, X≡1 módulo 3, y X−1 es imposible con peso positivo, pues la última entrada impar de cualquier camino deja un valor no divisible por 3 y los pasos pares conservan esa propiedad. Queda una I final.

Quitar esa I del centro y, del visitante, su último impar con sus b pares finales. El visitante termina en un valor 1 módulo 3, así que b es impar. Para los sitios anteriores, otra vez llamados X,Y, se obtiene

    Y+1 = 2ᵏ·(X+1)−d,   k=b,   3d=4·2ᵏ−2.

Para cada retroceso siguiente quitar I o IP del centro, indicado por a=0 o 1, y un impar con b pares del visitante. Escribir X′,Y′ para los sitios previos. Sustituir 3X′+1=2^(1+a)X y 3Y′+1=2^(1+b)Y. Entonces

    k′=k+b−a,    3d′=2·(2ᵇ(d+1)−1−(2ᵃ−1)·2^k′).

En cada paso se mantiene 2^(j+k)·3^(p−v)≤9·2ᴴ, con ambos relojes y pesos actualizados. Para k≥0 la cota de crecimiento en el prefijo restante vuelve a exigir un impar del visitante. En el corte 16, como w₁₆≥11 y v≤j, se necesita j+k≤v+6 y por tanto k≤6. Puede haber a lo sumo cinco pares en la palabra, pues empieza y termina con I y se dejan al menos dos I entre pares. El presupuesto original ya imponía j−v≤6 más el número de pares en la palabra. Así se pueden usar once como máximo para k y para el total de pares retirados del visitante. Las dos verificaciones comprueban que cada transición entera dentro del límite conserva k≥1.

En el corte 16, para el representante r del padre, se buscan las inversas del sitio

    Z=2ᵏ·(T¹⁶(r)+1)−d−1,   exponente w₁₆+2,   presupuesto 9·2^(16−k).

Todos los Z probados son positivos. Para n=r+589824t el destino se desplaza en 3^(w₁₆+2)·2ᵏt. [Recuperar el visitante](ARBOL_FINITO.md#cómo-se-recupera-al-visitante) garantiza que las inversas de la base contienen todas las posibilidades. Se admiten incluso visitantes que aún no fueran menores en r.

El [primer control](control_vecino_anterior.py) retrocede las palabras mediante los enteros k,d. Recorre 11 807 estados y conserva 116 pares terminales. El [segundo](verificar_vecino_anterior.py) construye un representante físico por lectura y retrocede sus preimágenes. La validez de las divisiones por tres es común a todos sus levantamientos, ya que al final de una palabra con u impares las alturas de los representantes difieren en múltiplos de 3ᵘ. Los dos coinciden en 788 800 cruces entre esos pares y las clases de origen. Sólo queda k=3 y d=−12 con la lectura indicada, de longitud 16. Los [seis testigos](visitas_menos_uno_20261215.jsonl) se revisan hacia adelante.

## Seis progresiones con primera fecha exacta

Para los primeros cinco padres, tomar t≥0 congruente con 0,2,3,5,8 módulo 9. Los padres correspondientes son 15775, 343455, 212383, 540063, 146847. Para el sexto se admite todo t≥0.

| Familia | Origen n | Menor m | j con Tʲ(m)=T³²(n)−1 |
|---|---|---|---:|
| Cinco padres | 2854174111+4294967296t | 2408209407+3623878656t | 27 |
| Padre 578671 | 33226544239+38654705664t | 29534705991+34359738368t | 35 |

Para cada s≥1 y cada padre, imponer T³²(n)+1=2ˢq y 3ˢq≡1 módulo 4. Se obtiene una progresión de paso 9·2^(34+s). La primera fecha de F es **34+s**, con reunión en T^(34+s)(n)=T^(j+s+2)(m). Todos los cortes posteriores a 16 y anteriores a esa fecha siguen dentro de la separación dos. En el padre 540063, t=5 y s=1, coinciden 24329010591 y 20527602687 en 66659715812 con relojes 35 y 30. En el sexto padre los relojes se invierten en el sentido de que el menor necesita tres pasos más que el origen.

[FamiliaTreintaDos](FamiliaTreintaDos.lean), [AlcanceTreintaDos](AlcanceTreintaDos.lean) y [SextaTreintaDos](SextaTreintaDos.lean) prueban los enunciados para cada parámetro y la existencia de índices arbitrariamente grandes. Se comprobó Lean 4.32.2 y los axiomas impresos están contenidos en propext, Classical.choice y Quot.sound.

## Aporte independiente

En las seis familias la racha inicial desde 16 dura un paso. Sólo podría usarse el primer nivel de los [ocho vecinos](SALIDA_OCHO.md). El sitio bajo u=(T¹⁶(n)−1)/2 es 4092 módulo 32768. En sus 64 restos módulo 2²¹ nunca se cumple la igualdad requerida con 3(u+1)−1 a 21 pasos. El corte binario 19 también queda fuera, verificado en los representantes. Cada progresión de la tabla con padre fijado pesa 1/2¹⁶ dentro de ese padre. El sufijo de s≥1 impares y dos pares ocupa en total 1/4. La ganancia exacta sobre lo pendiente es pequeña, 6/(6800·2¹⁶·4)=3/891289600. La unión pasa a 101927363031/365072220160. Estas seis progresiones permiten estudiar cómo se genera una reunión sin confundirla con una reducción ya contabilizada.

## Reproducción

Desde la carpeta de la ficha, con la [lista de los padres](RAMA_IMPAR.md#reproducción) en pendientes.txt, los comandos son

    python3 -B control_vecino_anterior.py --largo 16 --salida .
    python3 -B verificar_vecino_anterior.py --largo 16 --pendientes pendientes.txt --salida .
    python3 -B control_treinta_dos.py --largo 32

El [último control](control_treinta_dos.py) comprueba por [trayectorias](evidencia_treinta_dos.txt) las seis familias, la exclusión de las ayudas anteriores y las reuniones con s desde 1 hasta 32.
