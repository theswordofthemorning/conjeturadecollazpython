import CodexBDestinosDeUnResiduo

/- Codex B · Lectura de una pareja concreta en el conjunto de
   estados, sin aumentar su profundidad al crecer las potencias de 3. -/
namespace CodexBLecturaDeEstados
open CodexBEstadosDelResto (seccion estados recobra)
open CodexBSumasDeImpares (Forma desplaza)
open CodexBRecortarLosTritos (compatibilidad estable)
open CodexBDestinosDeUnResiduo (tiempo exacto hay)
open CodexBSemillaDeProgresion (B C)
open CodexBImagenExacta (imagen)
open Salidas (iterar)
open Reinicios (peso)
attribute [local irreducible] Salidas.T iterar peso
variable {M d h k q r a b j u z K L s : ℕ}
set_option maxHeartbeats 1700000

theorem necesaria (l : 0<q) (o : Nat.Coprime 2 q)
    (m : 3^(u+1)∣M) (n : q∣M)
    (g : b+2^j ≡ z [MOD 3^(u+1)])
    (p : ∃ A, Forma r A ∧ b+A ≡ z [MOD M]) :
    ∃ y∈estados u q r, b+2^j*y ≡ z [MOD q] := by
  obtain ⟨A,f,e⟩ := p
  have t : A%q∈seccion u q r (2^j) :=
    ⟨A,f,Nat.ModEq.add_left_cancel' b ((e.of_dvd m).trans g.symm),rfl⟩
  have v := CodexBPasoTernario.unidad 1 (by decide) j
  rw [mul_one] at v
  rw [←recobra l o v u r j Nat.ModEq.rfl] at t
  obtain ⟨y,i,c⟩ := t
  rw [CodexBDosOrdenesUnPeso.afin,add_zero] at c
  exact ⟨y,i,((show 2^j*y ≡ A [MOD q] from c).add_left b).trans (e.of_dvd n)⟩

theorem suficiente (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (w : Nat.Coprime 3 s) (f : q.totient=3^u*s) (t : u≤k) (v : 0<r)
    (l : z%3≠0) (b₁ : 3∣b) (g : b+2^j ≡ z [MOD 3^(u+1)])
    (p : ∃ y∈estados u q r, b+2^j*y ≡ z [MOD q]) :
    ∃ A, Forma r A ∧ b+A ≡ z [MOD 3^(k+1)*q] := by
  obtain ⟨i,_,e⟩ := CodexBDosPrefijosDeImpares.busca l b₁ k
  have m := Nat.ModEq.add_left_cancel' b
    ((e.of_dvd (Nat.pow_dvd_pow 3 (Nat.succ_le_succ t))).trans g.symm)
  obtain ⟨n,x,y⟩ := compatibilidad o w f t m
  rw [←estable o w f t v] at p
  obtain ⟨_,⟨A,a,d,rfl⟩,z₁⟩ := p
  refine ⟨_,desplaza a n,(Nat.modEq_and_modEq_iff_modEq_mul (c.pow_left _)).mp ⟨?_,?_⟩⟩
  · have a₁ := d.mul_left (2^n)
    rw [mul_one] at a₁
    exact ((a₁.trans x).add_left b).trans e
  exact ((y.mul (Nat.mod_modEq A q).symm).add_left b).trans z₁

theorem consulta (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (w : Nat.Coprime 3 s) (f : q.totient=3^u*s) (t : u<K+h)
    (p : a<B d h q) (b₁ : peso d a<K) (v : z%3≠0) (e : tiempo K h q L)
    (g : 3^(K-peso d a)*iterar d a+2^j ≡ 2^L*z [MOD 3^(u+1)]) :
    z∈imagen a (B d h q) (d+L) K ↔
      ∃ y∈estados u q (K-peso d a),
        3^(K-peso d a)*iterar d a+2^j*y ≡ 2^L*z [MOD q] := by
  rw [exacto l o p e v,and_iff_right b₁.le]
  unfold hay C
  constructor
  · exact necesaria l o (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 t) _)
      (dvd_mul_left _ _) g
  intro a₁
  have r : 0<K-peso d a := by omega
  have y := suficiente o c w f (by omega : u≤K+h-1) r
    (CodexBPasoTernario.unidad _ v L)
    (dvd_mul_of_dvd_left (dvd_pow_self _ r.ne') _) g a₁
  rwa [Nat.sub_add_cancel (by omega : 1≤K+h)] at y

end CodexBLecturaDeEstados
#print axioms CodexBLecturaDeEstados.necesaria
#print axioms CodexBLecturaDeEstados.suficiente
#print axioms CodexBLecturaDeEstados.consulta
