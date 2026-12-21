import CompruebaCentro

/- Generado por control/emiteCien.py. Sólo se suministran los límites
   de cada bloque. El núcleo recorre los candidatos de peso y de signo. -/
namespace ImparesSocio
set_option maxRecDepth 8000
set_option maxHeartbeats 0

private theorem hasta : sinCentro 100 166 true = true := by decide +kernel

private theorem bloque166_0 : Trozo 100 166 0 182 :=
  trozo (by decide +kernel)
private theorem linea166 : Trozo 100 166 0 182 :=
  bloque166_0

private theorem bloque167_0 : Trozo 100 167 0 256 :=
  trozo (by decide +kernel)
private theorem bloque167_256 : Trozo 100 167 256 363 :=
  trozo (by decide +kernel)
private theorem linea167 : Trozo 100 167 0 363 :=
  (une bloque167_0 bloque167_256)

private theorem bloque168_0 : Trozo 100 168 0 256 :=
  trozo (by decide +kernel)
private theorem bloque168_256 : Trozo 100 168 256 512 :=
  trozo (by decide +kernel)
private theorem bloque168_512 : Trozo 100 168 512 726 :=
  trozo (by decide +kernel)
private theorem linea168 : Trozo 100 168 0 726 :=
  (une bloque168_0 (une bloque168_256 bloque168_512))

private theorem bloque169_0 : Trozo 100 169 0 256 :=
  trozo (by decide +kernel)
private theorem bloque169_256 : Trozo 100 169 256 512 :=
  trozo (by decide +kernel)
private theorem bloque169_512 : Trozo 100 169 512 768 :=
  trozo (by decide +kernel)
private theorem bloque169_768 : Trozo 100 169 768 1024 :=
  trozo (by decide +kernel)
private theorem bloque169_1024 : Trozo 100 169 1024 1280 :=
  trozo (by decide +kernel)
private theorem bloque169_1280 : Trozo 100 169 1280 1452 :=
  trozo (by decide +kernel)
private theorem linea169 : Trozo 100 169 0 1452 :=
  (une (une bloque169_0 (une bloque169_256 bloque169_512)) (une bloque169_768 (une bloque169_1024 bloque169_1280)))

private theorem bloque170_0 : Trozo 100 170 0 256 :=
  trozo (by decide +kernel)
private theorem bloque170_256 : Trozo 100 170 256 512 :=
  trozo (by decide +kernel)
private theorem bloque170_512 : Trozo 100 170 512 768 :=
  trozo (by decide +kernel)
private theorem bloque170_768 : Trozo 100 170 768 1024 :=
  trozo (by decide +kernel)
private theorem bloque170_1024 : Trozo 100 170 1024 1280 :=
  trozo (by decide +kernel)
private theorem bloque170_1280 : Trozo 100 170 1280 1536 :=
  trozo (by decide +kernel)
private theorem bloque170_1536 : Trozo 100 170 1536 1792 :=
  trozo (by decide +kernel)
private theorem bloque170_1792 : Trozo 100 170 1792 2048 :=
  trozo (by decide +kernel)
private theorem bloque170_2048 : Trozo 100 170 2048 2304 :=
  trozo (by decide +kernel)
private theorem bloque170_2304 : Trozo 100 170 2304 2560 :=
  trozo (by decide +kernel)
private theorem bloque170_2560 : Trozo 100 170 2560 2816 :=
  trozo (by decide +kernel)
private theorem bloque170_2816 : Trozo 100 170 2816 2904 :=
  trozo (by decide +kernel)
private theorem linea170 : Trozo 100 170 0 2904 :=
  (une (une (une bloque170_0 (une bloque170_256 bloque170_512)) (une bloque170_768 (une bloque170_1024 bloque170_1280))) (une (une bloque170_1536 (une bloque170_1792 bloque170_2048)) (une bloque170_2304 (une bloque170_2560 bloque170_2816))))

private theorem bloque171_0 : Trozo 100 171 0 256 :=
  trozo (by decide +kernel)
private theorem bloque171_256 : Trozo 100 171 256 512 :=
  trozo (by decide +kernel)
private theorem bloque171_512 : Trozo 100 171 512 768 :=
  trozo (by decide +kernel)
private theorem bloque171_768 : Trozo 100 171 768 1024 :=
  trozo (by decide +kernel)
private theorem bloque171_1024 : Trozo 100 171 1024 1280 :=
  trozo (by decide +kernel)
private theorem bloque171_1280 : Trozo 100 171 1280 1536 :=
  trozo (by decide +kernel)
private theorem bloque171_1536 : Trozo 100 171 1536 1792 :=
  trozo (by decide +kernel)
private theorem bloque171_1792 : Trozo 100 171 1792 2048 :=
  trozo (by decide +kernel)
private theorem bloque171_2048 : Trozo 100 171 2048 2304 :=
  trozo (by decide +kernel)
private theorem bloque171_2304 : Trozo 100 171 2304 2560 :=
  trozo (by decide +kernel)
private theorem bloque171_2560 : Trozo 100 171 2560 2816 :=
  trozo (by decide +kernel)
private theorem bloque171_2816 : Trozo 100 171 2816 3072 :=
  trozo (by decide +kernel)
private theorem bloque171_3072 : Trozo 100 171 3072 3328 :=
  trozo (by decide +kernel)
private theorem bloque171_3328 : Trozo 100 171 3328 3584 :=
  trozo (by decide +kernel)
private theorem bloque171_3584 : Trozo 100 171 3584 3840 :=
  trozo (by decide +kernel)
private theorem bloque171_3840 : Trozo 100 171 3840 4096 :=
  trozo (by decide +kernel)
private theorem bloque171_4096 : Trozo 100 171 4096 4352 :=
  trozo (by decide +kernel)
private theorem bloque171_4352 : Trozo 100 171 4352 4608 :=
  trozo (by decide +kernel)
private theorem bloque171_4608 : Trozo 100 171 4608 4864 :=
  trozo (by decide +kernel)
private theorem bloque171_4864 : Trozo 100 171 4864 5120 :=
  trozo (by decide +kernel)
private theorem bloque171_5120 : Trozo 100 171 5120 5376 :=
  trozo (by decide +kernel)
private theorem bloque171_5376 : Trozo 100 171 5376 5632 :=
  trozo (by decide +kernel)
private theorem bloque171_5632 : Trozo 100 171 5632 5808 :=
  trozo (by decide +kernel)
private theorem linea171 : Trozo 100 171 0 5808 :=
  (une (une (une (une bloque171_0 bloque171_256) (une bloque171_512 (une bloque171_768 bloque171_1024))) (une (une bloque171_1280 (une bloque171_1536 bloque171_1792)) (une bloque171_2048 (une bloque171_2304 bloque171_2560)))) (une (une (une bloque171_2816 (une bloque171_3072 bloque171_3328)) (une bloque171_3584 (une bloque171_3840 bloque171_4096))) (une (une bloque171_4352 (une bloque171_4608 bloque171_4864)) (une bloque171_5120 (une bloque171_5376 bloque171_5632)))))

private theorem bloque172_0 : Trozo 100 172 0 256 :=
  trozo (by decide +kernel)
private theorem bloque172_256 : Trozo 100 172 256 512 :=
  trozo (by decide +kernel)
private theorem bloque172_512 : Trozo 100 172 512 768 :=
  trozo (by decide +kernel)
private theorem bloque172_768 : Trozo 100 172 768 1024 :=
  trozo (by decide +kernel)
private theorem bloque172_1024 : Trozo 100 172 1024 1280 :=
  trozo (by decide +kernel)
private theorem bloque172_1280 : Trozo 100 172 1280 1536 :=
  trozo (by decide +kernel)
private theorem bloque172_1536 : Trozo 100 172 1536 1792 :=
  trozo (by decide +kernel)
private theorem bloque172_1792 : Trozo 100 172 1792 2048 :=
  trozo (by decide +kernel)
private theorem bloque172_2048 : Trozo 100 172 2048 2304 :=
  trozo (by decide +kernel)
private theorem bloque172_2304 : Trozo 100 172 2304 2560 :=
  trozo (by decide +kernel)
private theorem bloque172_2560 : Trozo 100 172 2560 2816 :=
  trozo (by decide +kernel)
private theorem bloque172_2816 : Trozo 100 172 2816 3072 :=
  trozo (by decide +kernel)
private theorem bloque172_3072 : Trozo 100 172 3072 3328 :=
  trozo (by decide +kernel)
private theorem bloque172_3328 : Trozo 100 172 3328 3584 :=
  trozo (by decide +kernel)
private theorem bloque172_3584 : Trozo 100 172 3584 3840 :=
  trozo (by decide +kernel)
private theorem bloque172_3840 : Trozo 100 172 3840 4096 :=
  trozo (by decide +kernel)
private theorem bloque172_4096 : Trozo 100 172 4096 4352 :=
  trozo (by decide +kernel)
private theorem bloque172_4352 : Trozo 100 172 4352 4608 :=
  trozo (by decide +kernel)
private theorem bloque172_4608 : Trozo 100 172 4608 4864 :=
  trozo (by decide +kernel)
private theorem bloque172_4864 : Trozo 100 172 4864 5120 :=
  trozo (by decide +kernel)
private theorem bloque172_5120 : Trozo 100 172 5120 5376 :=
  trozo (by decide +kernel)
private theorem bloque172_5376 : Trozo 100 172 5376 5632 :=
  trozo (by decide +kernel)
private theorem bloque172_5632 : Trozo 100 172 5632 5888 :=
  trozo (by decide +kernel)
private theorem bloque172_5888 : Trozo 100 172 5888 6144 :=
  trozo (by decide +kernel)
private theorem bloque172_6144 : Trozo 100 172 6144 6400 :=
  trozo (by decide +kernel)
private theorem bloque172_6400 : Trozo 100 172 6400 6656 :=
  trozo (by decide +kernel)
private theorem bloque172_6656 : Trozo 100 172 6656 6912 :=
  trozo (by decide +kernel)
private theorem bloque172_6912 : Trozo 100 172 6912 7168 :=
  trozo (by decide +kernel)
private theorem bloque172_7168 : Trozo 100 172 7168 7424 :=
  trozo (by decide +kernel)
private theorem bloque172_7424 : Trozo 100 172 7424 7680 :=
  trozo (by decide +kernel)
private theorem bloque172_7680 : Trozo 100 172 7680 7936 :=
  trozo (by decide +kernel)
private theorem bloque172_7936 : Trozo 100 172 7936 8192 :=
  trozo (by decide +kernel)
private theorem bloque172_8192 : Trozo 100 172 8192 8448 :=
  trozo (by decide +kernel)
private theorem bloque172_8448 : Trozo 100 172 8448 8704 :=
  trozo (by decide +kernel)
private theorem bloque172_8704 : Trozo 100 172 8704 8960 :=
  trozo (by decide +kernel)
private theorem bloque172_8960 : Trozo 100 172 8960 9216 :=
  trozo (by decide +kernel)
private theorem bloque172_9216 : Trozo 100 172 9216 9472 :=
  trozo (by decide +kernel)
private theorem bloque172_9472 : Trozo 100 172 9472 9728 :=
  trozo (by decide +kernel)
private theorem bloque172_9728 : Trozo 100 172 9728 9984 :=
  trozo (by decide +kernel)
private theorem bloque172_9984 : Trozo 100 172 9984 10240 :=
  trozo (by decide +kernel)
private theorem bloque172_10240 : Trozo 100 172 10240 10496 :=
  trozo (by decide +kernel)
private theorem bloque172_10496 : Trozo 100 172 10496 10752 :=
  trozo (by decide +kernel)
private theorem bloque172_10752 : Trozo 100 172 10752 11008 :=
  trozo (by decide +kernel)
private theorem bloque172_11008 : Trozo 100 172 11008 11264 :=
  trozo (by decide +kernel)
private theorem bloque172_11264 : Trozo 100 172 11264 11520 :=
  trozo (by decide +kernel)
private theorem bloque172_11520 : Trozo 100 172 11520 11616 :=
  trozo (by decide +kernel)
private theorem linea172 : Trozo 100 172 0 11616 :=
  (une (une (une (une (une bloque172_0 bloque172_256) (une bloque172_512 (une bloque172_768 bloque172_1024))) (une (une bloque172_1280 (une bloque172_1536 bloque172_1792)) (une bloque172_2048 (une bloque172_2304 bloque172_2560)))) (une (une (une bloque172_2816 (une bloque172_3072 bloque172_3328)) (une bloque172_3584 (une bloque172_3840 bloque172_4096))) (une (une bloque172_4352 (une bloque172_4608 bloque172_4864)) (une bloque172_5120 (une bloque172_5376 bloque172_5632))))) (une (une (une (une bloque172_5888 bloque172_6144) (une bloque172_6400 (une bloque172_6656 bloque172_6912))) (une (une bloque172_7168 (une bloque172_7424 bloque172_7680)) (une bloque172_7936 (une bloque172_8192 bloque172_8448)))) (une (une (une bloque172_8704 (une bloque172_8960 bloque172_9216)) (une bloque172_9472 (une bloque172_9728 bloque172_9984))) (une (une bloque172_10240 (une bloque172_10496 bloque172_10752)) (une bloque172_11008 (une bloque172_11264 bloque172_11520))))))

private theorem bloque173_0 : Trozo 100 173 0 256 :=
  trozo (by decide +kernel)
private theorem bloque173_256 : Trozo 100 173 256 512 :=
  trozo (by decide +kernel)
private theorem bloque173_512 : Trozo 100 173 512 768 :=
  trozo (by decide +kernel)
private theorem bloque173_768 : Trozo 100 173 768 1024 :=
  trozo (by decide +kernel)
private theorem bloque173_1024 : Trozo 100 173 1024 1280 :=
  trozo (by decide +kernel)
private theorem bloque173_1280 : Trozo 100 173 1280 1536 :=
  trozo (by decide +kernel)
private theorem bloque173_1536 : Trozo 100 173 1536 1792 :=
  trozo (by decide +kernel)
private theorem bloque173_1792 : Trozo 100 173 1792 2048 :=
  trozo (by decide +kernel)
private theorem bloque173_2048 : Trozo 100 173 2048 2304 :=
  trozo (by decide +kernel)
private theorem bloque173_2304 : Trozo 100 173 2304 2560 :=
  trozo (by decide +kernel)
private theorem bloque173_2560 : Trozo 100 173 2560 2816 :=
  trozo (by decide +kernel)
private theorem bloque173_2816 : Trozo 100 173 2816 3072 :=
  trozo (by decide +kernel)
private theorem bloque173_3072 : Trozo 100 173 3072 3328 :=
  trozo (by decide +kernel)
private theorem bloque173_3328 : Trozo 100 173 3328 3584 :=
  trozo (by decide +kernel)
private theorem bloque173_3584 : Trozo 100 173 3584 3840 :=
  trozo (by decide +kernel)
private theorem bloque173_3840 : Trozo 100 173 3840 4096 :=
  trozo (by decide +kernel)
private theorem bloque173_4096 : Trozo 100 173 4096 4352 :=
  trozo (by decide +kernel)
private theorem bloque173_4352 : Trozo 100 173 4352 4608 :=
  trozo (by decide +kernel)
private theorem bloque173_4608 : Trozo 100 173 4608 4864 :=
  trozo (by decide +kernel)
private theorem bloque173_4864 : Trozo 100 173 4864 5120 :=
  trozo (by decide +kernel)
private theorem bloque173_5120 : Trozo 100 173 5120 5376 :=
  trozo (by decide +kernel)
private theorem bloque173_5376 : Trozo 100 173 5376 5632 :=
  trozo (by decide +kernel)
private theorem bloque173_5632 : Trozo 100 173 5632 5888 :=
  trozo (by decide +kernel)
private theorem bloque173_5888 : Trozo 100 173 5888 6144 :=
  trozo (by decide +kernel)
private theorem bloque173_6144 : Trozo 100 173 6144 6400 :=
  trozo (by decide +kernel)
private theorem bloque173_6400 : Trozo 100 173 6400 6656 :=
  trozo (by decide +kernel)
private theorem bloque173_6656 : Trozo 100 173 6656 6912 :=
  trozo (by decide +kernel)
private theorem bloque173_6912 : Trozo 100 173 6912 7168 :=
  trozo (by decide +kernel)
private theorem bloque173_7168 : Trozo 100 173 7168 7424 :=
  trozo (by decide +kernel)
private theorem bloque173_7424 : Trozo 100 173 7424 7680 :=
  trozo (by decide +kernel)
private theorem bloque173_7680 : Trozo 100 173 7680 7936 :=
  trozo (by decide +kernel)
private theorem bloque173_7936 : Trozo 100 173 7936 8192 :=
  trozo (by decide +kernel)
private theorem bloque173_8192 : Trozo 100 173 8192 8448 :=
  trozo (by decide +kernel)
private theorem bloque173_8448 : Trozo 100 173 8448 8704 :=
  trozo (by decide +kernel)
private theorem bloque173_8704 : Trozo 100 173 8704 8960 :=
  trozo (by decide +kernel)
private theorem bloque173_8960 : Trozo 100 173 8960 9216 :=
  trozo (by decide +kernel)
private theorem bloque173_9216 : Trozo 100 173 9216 9472 :=
  trozo (by decide +kernel)
private theorem bloque173_9472 : Trozo 100 173 9472 9728 :=
  trozo (by decide +kernel)
private theorem bloque173_9728 : Trozo 100 173 9728 9984 :=
  trozo (by decide +kernel)
private theorem bloque173_9984 : Trozo 100 173 9984 10240 :=
  trozo (by decide +kernel)
private theorem bloque173_10240 : Trozo 100 173 10240 10496 :=
  trozo (by decide +kernel)
private theorem bloque173_10496 : Trozo 100 173 10496 10752 :=
  trozo (by decide +kernel)
private theorem bloque173_10752 : Trozo 100 173 10752 11008 :=
  trozo (by decide +kernel)
private theorem bloque173_11008 : Trozo 100 173 11008 11264 :=
  trozo (by decide +kernel)
private theorem bloque173_11264 : Trozo 100 173 11264 11520 :=
  trozo (by decide +kernel)
private theorem bloque173_11520 : Trozo 100 173 11520 11776 :=
  trozo (by decide +kernel)
private theorem bloque173_11776 : Trozo 100 173 11776 12032 :=
  trozo (by decide +kernel)
private theorem bloque173_12032 : Trozo 100 173 12032 12288 :=
  trozo (by decide +kernel)
private theorem bloque173_12288 : Trozo 100 173 12288 12544 :=
  trozo (by decide +kernel)
private theorem bloque173_12544 : Trozo 100 173 12544 12800 :=
  trozo (by decide +kernel)
private theorem bloque173_12800 : Trozo 100 173 12800 13056 :=
  trozo (by decide +kernel)
private theorem bloque173_13056 : Trozo 100 173 13056 13312 :=
  trozo (by decide +kernel)
private theorem bloque173_13312 : Trozo 100 173 13312 13568 :=
  trozo (by decide +kernel)
private theorem bloque173_13568 : Trozo 100 173 13568 13824 :=
  trozo (by decide +kernel)
private theorem bloque173_13824 : Trozo 100 173 13824 14080 :=
  trozo (by decide +kernel)
private theorem bloque173_14080 : Trozo 100 173 14080 14336 :=
  trozo (by decide +kernel)
private theorem bloque173_14336 : Trozo 100 173 14336 14592 :=
  trozo (by decide +kernel)
private theorem bloque173_14592 : Trozo 100 173 14592 14848 :=
  trozo (by decide +kernel)
private theorem bloque173_14848 : Trozo 100 173 14848 15104 :=
  trozo (by decide +kernel)
private theorem bloque173_15104 : Trozo 100 173 15104 15360 :=
  trozo (by decide +kernel)
private theorem bloque173_15360 : Trozo 100 173 15360 15616 :=
  trozo (by decide +kernel)
private theorem bloque173_15616 : Trozo 100 173 15616 15872 :=
  trozo (by decide +kernel)
private theorem bloque173_15872 : Trozo 100 173 15872 16128 :=
  trozo (by decide +kernel)
private theorem bloque173_16128 : Trozo 100 173 16128 16384 :=
  trozo (by decide +kernel)
private theorem bloque173_16384 : Trozo 100 173 16384 16640 :=
  trozo (by decide +kernel)
private theorem bloque173_16640 : Trozo 100 173 16640 16896 :=
  trozo (by decide +kernel)
private theorem bloque173_16896 : Trozo 100 173 16896 17152 :=
  trozo (by decide +kernel)
private theorem bloque173_17152 : Trozo 100 173 17152 17408 :=
  trozo (by decide +kernel)
private theorem bloque173_17408 : Trozo 100 173 17408 17664 :=
  trozo (by decide +kernel)
private theorem bloque173_17664 : Trozo 100 173 17664 17920 :=
  trozo (by decide +kernel)
private theorem bloque173_17920 : Trozo 100 173 17920 18176 :=
  trozo (by decide +kernel)
private theorem bloque173_18176 : Trozo 100 173 18176 18432 :=
  trozo (by decide +kernel)
private theorem bloque173_18432 : Trozo 100 173 18432 18688 :=
  trozo (by decide +kernel)
private theorem bloque173_18688 : Trozo 100 173 18688 18944 :=
  trozo (by decide +kernel)
private theorem bloque173_18944 : Trozo 100 173 18944 19200 :=
  trozo (by decide +kernel)
private theorem bloque173_19200 : Trozo 100 173 19200 19456 :=
  trozo (by decide +kernel)
private theorem bloque173_19456 : Trozo 100 173 19456 19712 :=
  trozo (by decide +kernel)
private theorem bloque173_19712 : Trozo 100 173 19712 19968 :=
  trozo (by decide +kernel)
private theorem bloque173_19968 : Trozo 100 173 19968 20224 :=
  trozo (by decide +kernel)
private theorem bloque173_20224 : Trozo 100 173 20224 20480 :=
  trozo (by decide +kernel)
private theorem bloque173_20480 : Trozo 100 173 20480 20736 :=
  trozo (by decide +kernel)
private theorem bloque173_20736 : Trozo 100 173 20736 20992 :=
  trozo (by decide +kernel)
private theorem bloque173_20992 : Trozo 100 173 20992 21248 :=
  trozo (by decide +kernel)
private theorem bloque173_21248 : Trozo 100 173 21248 21504 :=
  trozo (by decide +kernel)
private theorem bloque173_21504 : Trozo 100 173 21504 21760 :=
  trozo (by decide +kernel)
private theorem bloque173_21760 : Trozo 100 173 21760 22016 :=
  trozo (by decide +kernel)
private theorem bloque173_22016 : Trozo 100 173 22016 22272 :=
  trozo (by decide +kernel)
private theorem bloque173_22272 : Trozo 100 173 22272 22528 :=
  trozo (by decide +kernel)
private theorem bloque173_22528 : Trozo 100 173 22528 22784 :=
  trozo (by decide +kernel)
private theorem bloque173_22784 : Trozo 100 173 22784 23040 :=
  trozo (by decide +kernel)
private theorem bloque173_23040 : Trozo 100 173 23040 23231 :=
  trozo (by decide +kernel)
private theorem linea173 : Trozo 100 173 0 23231 :=
  (une (une (une (une (une (une bloque173_0 bloque173_256) (une bloque173_512 (une bloque173_768 bloque173_1024))) (une (une bloque173_1280 (une bloque173_1536 bloque173_1792)) (une bloque173_2048 (une bloque173_2304 bloque173_2560)))) (une (une (une bloque173_2816 bloque173_3072) (une bloque173_3328 (une bloque173_3584 bloque173_3840))) (une (une bloque173_4096 (une bloque173_4352 bloque173_4608)) (une bloque173_4864 (une bloque173_5120 bloque173_5376))))) (une (une (une (une bloque173_5632 bloque173_5888) (une bloque173_6144 (une bloque173_6400 bloque173_6656))) (une (une bloque173_6912 (une bloque173_7168 bloque173_7424)) (une bloque173_7680 (une bloque173_7936 bloque173_8192)))) (une (une (une bloque173_8448 (une bloque173_8704 bloque173_8960)) (une bloque173_9216 (une bloque173_9472 bloque173_9728))) (une (une bloque173_9984 (une bloque173_10240 bloque173_10496)) (une bloque173_10752 (une bloque173_11008 bloque173_11264)))))) (une (une (une (une (une bloque173_11520 bloque173_11776) (une bloque173_12032 (une bloque173_12288 bloque173_12544))) (une (une bloque173_12800 (une bloque173_13056 bloque173_13312)) (une bloque173_13568 (une bloque173_13824 bloque173_14080)))) (une (une (une bloque173_14336 (une bloque173_14592 bloque173_14848)) (une bloque173_15104 (une bloque173_15360 bloque173_15616))) (une (une bloque173_15872 (une bloque173_16128 bloque173_16384)) (une bloque173_16640 (une bloque173_16896 bloque173_17152))))) (une (une (une (une bloque173_17408 bloque173_17664) (une bloque173_17920 (une bloque173_18176 bloque173_18432))) (une (une bloque173_18688 (une bloque173_18944 bloque173_19200)) (une bloque173_19456 (une bloque173_19712 bloque173_19968)))) (une (une (une bloque173_20224 (une bloque173_20480 bloque173_20736)) (une bloque173_20992 (une bloque173_21248 bloque173_21504))) (une (une bloque173_21760 (une bloque173_22016 bloque173_22272)) (une bloque173_22528 (une bloque173_22784 bloque173_23040)))))))

theorem cien {H L r s : ℕ} (h : Centro 100 H L r s) : 174 ≤ L := by
  have d := sinCentro_ok (s:=s) true hasta (reducir h)
  by_contra! g
  interval_cases L
  · exact completa linea166 (by decide) h
  · exact completa linea167 (by decide) h
  · exact completa linea168 (by decide) h
  · exact completa linea169 (by decide) h
  · exact completa linea170 (by decide) h
  · exact completa linea171 (by decide) h
  · exact completa linea172 (by decide) h
  · exact completa linea173 (by decide) h

theorem optimo_cien {H P : ℕ} (hH : 0 < H) : Posible 100 H P ↔ 201 ≤ P := by
  constructor
  · rintro ⟨L,r,s,c,h,g⟩
    exact presupuesto (d:=26) (cien c) h g (by decide +kernel)
  · intro h
    have c : Centro 100 1 174 13255 1 := by unfold Centro; decide +kernel
    exact prolongar (desplaza c hH) (d:=201) (by decide +kernel) (by decide) h

end ImparesSocio
#print axioms ImparesSocio.cien
#print axioms ImparesSocio.optimo_cien
