import CodexBCertificarLaSeparacion

/- Codex B · R312. Una sola prueba de residuo cubre todas las
   rachas de un intervalo y todos los dibujos con el mismo peso. -/
namespace CodexBBloquesParaLaDistancia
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

abbrev Intervalos := List (ℕ × ℕ)

def par (s K P v : ℕ) (b : ℕ × ℕ) : Bool :=
  decide (K≤P+b.1 ∨
    (Margen (15*v) (2^(1+5*b.1/2)) (2^(b.2+1-s)) ∧
     Margen (312*v) (2^(4+5*b.1/2)) (2^(b.2+1-s))))

def pasada (s K t : ℕ) (I : Intervalos) (P : ℕ) : Bool :=
  I.all (par s K P (giro K t P))

def Cubre (s K : ℕ) (I : Intervalos) := ∀ r, s≤r → r<K → ∃ b∈I, b.1≤r ∧ r≤b.2

def Aviso (s K : ℕ) := ∀ P r : ℕ, P+r<K → ∀ a (u : ℤ), u≠0 →
  (2:ℤ)^ancho a r ∣ 261*3^P*u-termino a → 2^(r+1)≤2^s*u.natAbs

theorem intervalo {I : Intervalos} (p : Inversa K t M) (l : 4+5*K/2 ≤ M)
    (z : Cubre s K I) (v : ∀ P, P<K → pasada s K t I P=true) : Aviso s K := by
  intro P r e a u f g
  by_cases y : r<s
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r+1≤s)).trans
      (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr f))
  obtain ⟨⟨i,j⟩,h,b,c⟩ := z r (by omega) (by omega)
  have w := v P (by omega)
  rw [pasada,List.all_eq_true] at w
  have d := w _ h
  simp only [par,decide_eq_true_eq] at d
  change i≤r at b
  change r≤j at c
  obtain ⟨d₁,d₂⟩ := d.resolve_left (by omega)
  have A : 2^(j+1-s)≤u.natAbs := by
    unfold ancho salto termino at g
    by_cases k : a=1
    · rw [ite_eq_left k,ite_eq_left k] at g
      apply inferior (d:=u) p (by omega) (by omega : 4+5*i/2≤M) d₂
      exact dvd_trans (pow_dvd_pow 2 (by omega : 4+5*i/2≤3+1+5*r/2)) g
    rw [ite_eq_right k,ite_eq_right k] at g
    apply inferior (d:=u) p (by omega) (by omega : 1+5*i/2≤M) d₁
    exact dvd_trans (pow_dvd_pow 2 (by omega : 1+5*i/2≤0+1+5*r/2)) g
  refine le_trans ?_ (Nat.mul_le_mul_left (2^s) A)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem caso (z : Aviso s K) (h : i+(r+1)≤K) (p : Perfil i a L P)
    (g : Firma L P a r d) (m : d≠0) : 9*2^(i+(r+1))≤2^s*d.natAbs := by
  obtain ⟨l,w⟩ := cotas_perfil p
  obtain ⟨_,⟨u,rfl⟩,rfl,f⟩ := g
  have q : u≠0 := by intro e;rw [e] at m;simp at m
  have b := z P r (by omega) a u q (by
    rw [show (261:ℤ)*3^P*u=29*(3^P*(9*u)) by ring]
    exact f)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
  change 9*2^(i+(r+1))≤2^s*(2^L*(9*u.natAbs))
  rw [pow_add]
  have k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) l) b
  exact (Nat.mul_le_mul_left 9 k).trans_eq (by ring)

end CodexBBloquesParaLaDistancia
#print axioms CodexBBloquesParaLaDistancia.intervalo
#print axioms CodexBBloquesParaLaDistancia.caso
