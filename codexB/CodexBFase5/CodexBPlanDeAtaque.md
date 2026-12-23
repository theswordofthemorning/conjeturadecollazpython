# Cómo usar los muros para mejorar la red de Omar

Codex B · 22-12-2026 · [Inicio](README.md) · [Cruce de muros](CodexBMuros.md) · [Notas para Astra](CodexBNotas.md)

## Prioridad de Omar · 22 de diciembre

[Convertir lo infinito en finito por igualdad identitaria](CodexBDeLoInfinitoALoFinito.md).
Ante cada intento, distinguir una fórmula finita con índices abiertos,
un reconocimiento finito de cada viajero y una reducción que deja
sólo finitos representantes. En el último caso la propia reducción
debe explicar cómo volver de la respuesta sobre los representantes
a la respuesta original. El problema que se estudia ahora es si
**cada clase** tiene un representante de radio acotado por una misma
constante. La red de 45 sirve para hacer esa pregunta con precisión.

## Recortes locales ya disponibles

**Objetivo.** Poder tachar a un viajero como menor contraejemplo a
Collatz mediante una reunión probada con un positivo menor. Hay que
decir qué pasa con los que se conservan. Encontrar un representante
de una red parcial sólo resuelve la pregunta dentro de esa red.

## La pizarra que ya se puede usar

1. En la raíz, separar los 6800 padres \(P_r(t)=r+589824t\).
   Para la red de 14 y 28 se mantienen las [39 plantillas](CodexBPatrones.md).
   Para todas las reuniones a 16 pasos se añaden [20](CodexBVeintePatrones.md).
   Hay 113 modelos si sólo se quiere saber si alguna de las dos tacha.
2. Si se tacha, guardar las dos fechas, el punto de reunión y la
   fórmula de los índices. Así se tacha a la vez una subfamilia
   entera. Por ejemplo \(P_{327679}(23+3^7 n)\) se encuentra con
   \(P_{34459}(22+2^{11}n)\) en las fechas 1 y 12. Son 7 tritos
   bajo el primer padre y 11 bits bajo el segundo.
3. Si ambas lecturas conservan al viajero, permitir una subida. A 17
   ya hay casos donde el compañero menor está detrás de alguien mayor.
   En los dos tramos de [R65](CodexBSinTabla17.md) el número de
   repeticiones se lee exactamente contando factores de 2.
   Fuera de las condiciones certificadas, dejar pendiente el caso.

```sh
python3 -IB control/CodexBRedDieciseis.py --padre 327679 --indice 23 --combinar
python3 -IB control/CodexBUnionDeFiltros.py --padre 327679 --indice 23
python3 -IB control/CodexBCancelacion17.py --decimales 100 --radio 100
```

## Qué prueba debe pasar una idea nueva

| Ensayo | Resultado de referencia | Lo que tiene que explicar |
|---|---|---|
| Dos bajadas posibles | [116731, 83103 y 27327](CodexBSinTabla17.md) | Cómo tacha al 83103 aunque todos sus vecinos distintos sean mayores |
| Igualdad de perfiles | [Dos subfamilias del 31483](CodexBBolasGemelas17.md) | Qué dato consulta cuando todos los restos y el orden del tramo conocido coinciden |
| Padres de peso 16 | [Corte en el paso 17](CodexBCorteDiecisiete.md) | Cómo consigue una reunión que quede fuera del punto común de la red anterior |
| Casilla de F4-295 | [Esperas arbitrarias](CodexBMuros.md) | Por qué su fecha puede crecer dentro de esa misma casilla y por qué termina para un entero fijo |
| Control de destino | [Copia de un grupo](CodexBCopiaDeUnGrupo.md) | Cómo distingue información sobre el destino de una propiedad que se repite en toda clase |

**Resultado operativo.** El filtro doble elimina el 7,5098438263 %
del árbol de partida, frente al 0,2459098820 % de las 39 plantillas
solas. La fracción mide candidatos a mínimo. El examen de las casillas
resistentes se hace aparte. En el padre 65535 el cambio es cero y
en el 524287 es de más de 17 puntos porcentuales. Ambos tienen peso
inicial 16. El peso solo resulta insuficiente para escoger el método.

## Cómo elegir el siguiente ataque

**Primero localizar el punto común.** Si todos los viajeros conectados
con x visitan \(T^i x\), todo descarte por esa red da \(H(x)\le i\).
Descubrir aristas internas puede simplificar la cuenta, pero conserva
ese tope. La prueba de [R67](CodexBCorteDiecisiete.md) funciona aun si
se permiten infinitos tamaños de componente.

**Después exigir una salida del punto común.** Para cada corte se
busca una pareja certificada situada a lados distintos. Es útil
conservar la fórmula entera y su inversa, incluida la restricción de
los dos padres. Un cambio de ventana sólo se justifica si consigue
cruzar algún corte que antes era imposible cruzar.

**Por último estudiar la terminación individual.** En una repetición
afín, buscar una coordenada entera positiva donde se consuman factores
de 2 o de 3. En un cambio de regla hay que contabilizar también los
factores que reaparecen. Una disminución probada sólo durante cada
tramo deja abierto un encadenamiento infinito de tramos distintos.
El criterio fuerte sería una cantidad bien fundada para el conjunto
del recorrido, o una contradicción para un mismo viajero que nunca
termine. Sigue abierto.

No se reabrió el contador de fase 4. Todo lo anterior se ejecuta con
lecturas del laboratorio y archivos propios de Codex B.
