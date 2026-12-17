# Ratón, Leonas, Cigarras y Vicuñas · Un margen creciente sobre la altura

17 de diciembre de 2026 · C156, B147 y A146 · [Bloques](FECHA_ELEGIDA.md) · [Evidencia](evidencia_demora_logaritmica.txt)

## Qué plazo falla

**Para alturas h arbitrariamente grandes hay índices derechos elegidos sin hoja de código menor hasta h+⌊log₂ h⌋−1 inclusive.** En particular, para cualquier C natural falla el plazo h+C en infinitas alturas. La afirmación deja abierta la existencia de un plazo para cada origen y la suficiencia de un plazo proporcional a h con coeficiente mayor que uno.

Aquí 2ʰ≤p<2ʰ⁺¹, el origen derecho es x=81p+20 y su código w=2p+1. Se prolonga T después de 1, con T(a)=a/2 en pares y (3a+1)/2 en impares. Se consideran todas las fechas de 0 a H y todas las rutas P, D, R, V de [bajada estricta](LISTA_TERMINALES.md#regla-exacta) en cada fecha. D(w,H) significa que alguna hoja s tiene [código distinguido](PRIMER_CODIGO.md) C(s)<w. Todo el resultado se refiere a este criterio en el propio origen. Otros lados de la red pueden dar descenso antes.

## El índice

Fijar j≥0. Se elegirá m con 2ʲ≤m<17·2ʲ. Tomar

    k=3+18m,    z=8ᵏ·17,    n=9ᵏ·17,
    p=(16z−25)/81,    h=3k+1=10+54m.

Se tiene z≡37 módulo 81. Las fórmulas de [entrada](EntrarBloques.lean) con r=1 y v=(4z−1)/3 dan un elegido, 27w≤16z+9 y Tʰ(x)=24n−7. Los [bloques de tres](BloquesCodigo.lean) excluyen una hoja de código menor en toda fecha anterior a h. Las dos desigualdades que definen h se siguen de la fórmula de p.

## El ajuste del exponente

Se exige 9n≡1 módulo 2ʲ⁺⁸. Para A=17·9⁴ y B=9¹⁸ se tiene 9n=A·Bᵐ, A≡1 módulo 16 y B≡17 módulo 32. Por inducción,

    B^(2^d)=1+16·2^d·u_d,    u_d impar.

Al cuadrar, el nuevo factor impar es u_d·(1+8·2^d·u_d). Empezar en un entero c≥0. Si A·Bᵐ≡1 módulo 16·2ᵈ, incrementar m en 2ᵈ cambia exactamente la cifra que falta para el módulo doble. En d pasos se consigue un m en [c,c+2ᵈ) que cumple la congruencia correspondiente a d. [LevantarCola.ajustar](LevantarCola.lean) usa c=2ʲ y d=j+4.

## La cola impar

Desde a=24n−7 las cinco fechas siguientes son

    36n−10,   18n−5,   27n−7,   (27n−7)/2,   (27n−7)/4.

Las primeras cinco entradas, empezando por a, son pares o congruentes con 1 módulo 4. Ninguna de ellas incorpora hojas nuevas al avanzar un paso. El quinto resultado más uno vale 3(9n−1)/4, múltiplo de 2ʲ⁺⁶. En los siguientes j+3 pasos la entrada es 15 módulo 16, pues un paso impar multiplica su sucesor entero por 3/2. Por [FechasTerminales.ocho](FechasTerminales.lean), tampoco se incorporan hojas nuevas en esos pasos. En consecuencia basta controlar las hojas de a.

Poner s=(9n−3)/2. Se tiene s≡15 módulo 16 y s≡0 módulo 3. La rama R de a da el terminal 16n−5. La rama D da 4s+1. Desde este último sólo caben las dos posibilidades siguientes.

- D da 3s+1, donde sólo P es posible y lleva a T(s). El paso de s a T(s) no añade hojas.
- V da 2s, donde sólo P es posible y lleva a s.

En s sólo podría actuar V. Si actúa, la hoja es ⌊s/2⌋ porque F cambia de clase módulo 4, el hijo es 7 módulo 12 y resulta terminal. En otro caso la hoja es s. Por tanto toda hoja t satisface 9n≤4t+5. [ColaImparCodigo.extremo](ColaImparCodigo.lean) formaliza la cota para cualquier n múltiplo de tres con 9n≡1 módulo 2⁵⁺ʳ y hasta 5+r pasos.

## Cierre

Como k≥18, la desigualdad 9¹⁸≥8·8¹⁸ da n≥8z. Luego 27w≤16z+9≤t+14, lo que implica C(t)≥w. Así se excluye D(w,h+8+j). Se cumple

    54·2ʲ≤h<2^(j+10),    h+⌊log₂ h⌋−1≤h+8+j.

[DemoraLogaritmica.escala, logaritmo y sinMargen](DemoraLogaritmica.lean) cierran las tres versiones. El índice j controla la escala. Distintos j pueden producir la misma altura. La cota inferior de h garantiza que el conjunto de alturas es ilimitado.

## Control independiente

El [programa](control_demora_logaritmica.py) busca m por enumeración modular en el intervalo para j=0…12. Para j=0…5 compara la lista con todas las ramas del prefijo, también en la fecha final. Comprueba por separado los dos posibles resultados de la rama derecha, con n=57 y n=153. La [evidencia](evidencia_demora_logaritmica.txt) recoge las dependencias de Lean y los resultados del comando

    python3 -B control_demora_logaritmica.py --hasta 12 --prefijos 5
