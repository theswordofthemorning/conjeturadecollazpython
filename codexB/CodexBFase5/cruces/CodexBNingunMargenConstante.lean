import CodexBPrimerFalloDeSeis

/- Codex B · R316. Para toda pérdida fija de bits vuelven a
   existir dibujos iguales entre sitios que violan ese margen.
   Se usa sólo el levantamiento de las potencias de nueve. -/
namespace CodexBNingunMargenConstante
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBRelojDeLosTres (reloj a_derecha copia transporta)
open CodexBDistanciaEntreDosRachas (Puro quita junta)
open CodexBLaUltimaCifraDistintaDeTres (Borde salto termino ancho plazo correccion)
open CodexBUltimoTipoSuficiente (Filas afin relojes exacta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBElPesoFirmaLaDiferencia (Perfil Firma Corte filas necesaria coincide)
open CodexBTodasLasDistanciasDelDibujo (Otro Admite mapa)
open CodexBCertificarLaSeparacion (Margen Inversa giro inferior cotas_perfil)
open CodexBDelHuecoALaTriangulacion (Hueco triangula garantiza)
open CodexBPerfilesPorFilas (recta_d)
open CodexBElPerfilRealizaLaDiferencia (realiza)
open CodexBPrimerFalloDeSeis (testigo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

theorem nueve (n : ℕ) :
    ∃ z : ℕ, 3^(2^(n+1))=1+2^(n+3)*(1+2*z) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+2^(n+1)*(1+2*z)^2,?_⟩
    rw [pow_succ _ (n+1),pow_mul,h,pow_add _ n 3,
      show n+1+3=n+4 by omega,pow_add,pow_succ]
    ring

theorem impar (p : ℕ) : ∃ z : ℕ, 261*3^p=1+2*z := by
  induction p with
  | zero => exact ⟨130,rfl⟩
  | succ p ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨1+3*z,by rw [pow_succ,←mul_assoc,h];ring⟩

theorem eleva (n B : ℕ) : ∃ p≥B, ∃ t : ℕ, 261*3^p=15+2^(n+3)*t := by
  induction n with
  | zero =>
    obtain ⟨a,h⟩ := nueve B
    refine ⟨2^(B+1)+1,?_,96+261*3*2^B*(1+2*a),?_⟩
    · have := Nat.lt_two_pow_self (n:=B+1)
      omega
    rw [pow_succ 3,h,pow_add];ring
  | succ n ih =>
    obtain ⟨p,l,t,h⟩ := ih
    rcases Nat.even_or_odd t with ⟨u,rfl⟩|⟨u,rfl⟩
    · refine ⟨p,l,u,?_⟩
      rw [show n+1+3=n+3+1 by omega,pow_succ,h];ring
    obtain ⟨a,g⟩ := nueve n
    obtain ⟨b,w⟩ := impar p
    refine ⟨p+2^(n+1),l.trans (Nat.le_add_right ..),u+1+a+b+2*a*b,?_⟩
    rw [pow_add 3 p,g,←mul_assoc,mul_add,mul_one,
      show n+1+3=n+3+1 by omega,pow_succ 2 (n+3)]
    conv_lhs =>
      arg 1;rw [h]
    rw [w];ring

theorem dibujos (r B : ℕ) : ∃ p≥B, Ocurre (p+(r+1)) (2^p*9) := by
  obtain ⟨p,l,t,f⟩ := eleva (1+5*r/2) B
  refine ⟨p,l,?_⟩
  rw [←mul_one (9:ℤ)]
  apply testigo
  apply dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 1+5*r/2≤1+5*r/2+3))
  have e := congrArg (fun i : ℕ=>(i:ℤ)) f
  push_cast at e
  exact ⟨(t:ℤ),by rw [mul_one,e];ring⟩

theorem pierde (s B : ℕ) : ∃ k>B, ¬Hueco k s := by
  obtain ⟨p,l,g⟩ := dibujos s B
  refine ⟨p+(s+1),by omega,fun z=>?_⟩
  have h := z _ (by positivity) g
  rw [Int.natAbs_mul,Int.natAbs_pow,pow_add,pow_succ] at h
  change 9*(2^p*(2^s*2)) ≤ 2^s*(2^p*9) at h
  have u : 0<2^s*(2^p*9) := by positivity
  nlinarith only [h,u]

end CodexBNingunMargenConstante
#print axioms CodexBNingunMargenConstante.nueve
#print axioms CodexBNingunMargenConstante.impar
#print axioms CodexBNingunMargenConstante.eleva
#print axioms CodexBNingunMargenConstante.dibujos
#print axioms CodexBNingunMargenConstante.pierde
