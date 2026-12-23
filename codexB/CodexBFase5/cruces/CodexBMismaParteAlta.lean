import CodexBExcepcionesMitad

/- Codex B · La parte alta de un origen coincide literalmente con la
   parte alta del destino al quitar tantos tritos como impares.
   Dos llegadas de peso común fijan por ello un intervalo preciso. -/
namespace CodexBMismaParteAlta
open Salidas Reinicios CodexBResiduoTrazo CodexBTrazo CodexBBandaPeso
open CodexBFilasEnteras CodexBExcepcionesMitad CodexBTamanoSocio IgualdadIdentitaria
variable {x y z d w n M L j : ℕ}

def Bloques (M L n x : ℕ) :=
  ∀ d≥22399*n, ∃ t>0, Filas M L t d (peso (D n) x) (iterar (D n) x)

def Cerca (d j x y : ℕ) := x<2^j*y+2^d ∧ 2^j*y<x+2^d

theorem arriba (p : Trazo d w x y) : y/3^w=x/2^d := by
  let t := x%2^d
  have h : t<2^d := Nat.mod_lt _ (by positivity)
  have v := alzar d t (x/2^d)
  rw [show t+2^d*(x/2^d)=x from Nat.mod_add_div _ _,p.1,p.2] at v
  have e : iterar d t<3^w := by
    rw [v.2]
    simpa only [mul_one] using tamano (J:=d) (r:=t) (b:=1) (by simpa only [mul_one] using h)
  rw [v.1,←v.2,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt e,zero_add]

theorem misma (l : j≤d) (p : Trazo d w x z) (q : Trazo (d-j) w y z) :
    x/2^d=(2^j*y)/2^d := by
  rw [←arriba p,arriba q]
  conv => rhs;rw [show 2^d=2^j*2^(d-j) by rw [←pow_add,Nat.add_sub_of_le l],
    Nat.mul_div_mul_left _ _ (by positivity)]

theorem distancia (l : j≤d) (p : Trazo d w x z) (q : Trazo (d-j) w y z) :
    Cerca d j x y := by
  have v := misma l p q
  have t := Nat.mod_add_div x (2^d)
  have u := Nat.mod_add_div (2^j*y) (2^d)
  have a := Nat.mod_lt x (by positivity : 0<2^d)
  have b := Nat.mod_lt (2^j*y) (by positivity : 0<2^d)
  rw [v] at t
  unfold Cerca
  omega

theorem sube (k : 0<M) (L : ℕ) :
    ∃ N, ∀ n≥N, ∀ x, x%2^D n∉malas n → Bloques M L n x := by
  obtain ⟨N,h⟩ := reloj (by decide : 0<1) (M*(L+2))
  refine ⟨N,?_⟩
  intro n c x p d f
  let r := x%2^D n
  let u := x/2^D n
  have a := alzar (D n) r u
  rw [show r+2^D n*u=x from Nat.mod_add_div _ _] at a
  obtain ⟨t,b,g⟩ := h n c r (Nat.mod_lt _ (by positivity)) p d f
  rw [a.1,a.2]
  apply coloca (x:=t+2^d*u) k (by rw [mul_zero];omega)
  intro i l
  have q := g i l 0 (by decide)
  simp only [zero_add,one_mul] at q
  have y := alzar d (t+i) u
  rw [q.1,q.2] at y
  rw [show t+2^d*u+i=t+i+2^d*u by omega]
  exact y

theorem division (h : Bloques M L n x) (l : j≤n) :
    ∃ t>0, ∀ i≤L, ∀ r<M,
      let y := r+M*(t+i)
      Trazo (D n-j) (peso (D n) x) y (iterar (D n) x) ∧
      x/2^D n=(2^j*y)/2^D n ∧ Cerca (D n) j x y ∧ Identicos x y := by
  have u : j≤D n := by unfold D;omega
  obtain ⟨t,o,c⟩ := h (D n-j) (by unfold D;omega)
  have p : Trazo (D n) (peso (D n) x) x (iterar (D n) x) := ⟨rfl,rfl⟩
  refine ⟨t,o,?_⟩
  intro i g r b
  have q := c i g r b
  exact ⟨q,misma u p q,distancia u p q,
    ⟨_,_,(limites p).2.2.trans (limites q).2.2.symm⟩⟩

theorem entrega (k : 0<M) (L : ℕ) :
    ∃ N, ∀ n≥N, ∀ x, x%2^D n∉malas n → ∀ j≤n,
      ∃ t>0, ∀ i≤L, ∀ r<M, Cerca (D n) j x (r+M*(t+i)) ∧ Identicos x (r+M*(t+i)) := by
  obtain ⟨N,h⟩ := sube k L
  refine ⟨N,fun n b x v j l=>?_⟩
  obtain ⟨t,o,c⟩ := division (h n b x v) l
  exact ⟨t,o,fun i g r u=>(c i g r u).2.2⟩

end CodexBMismaParteAlta
#print axioms CodexBMismaParteAlta.arriba
#print axioms CodexBMismaParteAlta.distancia
#print axioms CodexBMismaParteAlta.sube
#print axioms CodexBMismaParteAlta.division
#print axioms CodexBMismaParteAlta.entrega
