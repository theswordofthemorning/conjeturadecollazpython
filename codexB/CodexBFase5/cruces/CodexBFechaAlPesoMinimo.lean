import CodexBDosPrefijosDeImpares

/- Codex B · Para M=2^d·3^h, peso mínimo d+1 y fecha mínima
   d+2·3^(d+h) a ese peso. Todas las clases y todos los destinos.
   Basta una clase de d unos para imponer el plazo. -/
namespace CodexBFechaAlPesoMinimo
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C inicio cota)
open CodexBVentanaTernaria (largo)
open CodexBPesoNecesario (Pleno)
open CodexBDosPrefijosDeImpares (unos coloca espacio)
attribute [local irreducible] Salidas.T iterar peso
variable {d h N L a p z r i A x : ℕ}
set_option maxHeartbeats 2000000

theorem cabe (b : A<C p h 1) (w : p+r=d) (u : z%3≠0)
    (t : largo (d+h)≤L) (f : x≤2*unos r) (g : i<largo (d+h)) :
    3^(r+1)*A+(3*x+2^i)≤2^L*z := by
  have l := g.trans_le t
  have c := Nat.le_mul_of_pos_right (2^L) (show 0<z by omega)
  have m : 2*2^i≤2^L := by
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) l
  by_cases n : 0<d+h
  · have q := espacio n t
    have v := Nat.mul_lt_mul_of_pos_left b (by positivity : 0<3^(r+1))
    unfold C at v
    rw [mul_one,←pow_add,show r+1+(p+h)=d+h+1 by omega] at v
    have k := Nat.pow_le_pow_right (n:=3) (by decide) (show r≤d+h by omega)
    have e := CodexBDosPrefijosDeImpares.suma r
    have : 0<2^r := by positivity
    rw [pow_succ 3 (d+h)] at v q
    omega
  have g₁ : A=0 := by
    have r₁ : p=0 := by omega
    have r₂ : h=0 := by omega
    simp [C,r₁,r₂] at b
    omega
  rw [show r=0 by omega] at f
  norm_num [unos] at f
  rw [g₁,mul_zero];omega

theorem suficiente (t : largo (d+h)≤L) :
    Pleno (B d h 1) (d+1) (d+L) := by
  intro a f
  ext z
  constructor
  · rintro ⟨x,g,_,e,rfl⟩
    exact CodexBTodosLosResiduos.necesario g (by rw [e];omega)
  intro u
  let p := peso d a
  let r := d-p
  have k : p≤d := CodexBTrazo.cota _ _
  have w : p+r=d := by unfold r;omega
  have c := CodexBPasoTernario.unidad z u L
  obtain ⟨x,i,b,l,t₁,t₂⟩ := coloca (by omega : r≤d+h) c
    (show 3∣3^(r+1)*iterar d a from dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega : r+1≠0)) _)
  have b₁ := inicio f
  have j : p+(r+1)=d+1 := by omega
  have v := cabe (cota b₁) w (show z%3≠0 from u) t b l
  exact CodexBSuficienciaDeLasSumas.construye b₁ j u
    (fun _ e=>t₁ _ ((show i+1≤L from l.trans_le t).trans e))
    (by rw [C,mul_one,show d+1+h=d+h+1 by omega];exact t₂) v

theorem fuerza (k : peso d a=d)
    (g : imagen a (B d h 1) (d+L) (d+1)=destinos) : largo (d+h)≤L := by
  let H := d+h
  let j := largo H-1
  let y := iterar d a
  have t : j<largo H := by
    have : 0<largo H := by unfold largo;positivity
    unfold j;omega
  obtain ⟨z,_,r⟩ := CodexBDosOrdenesUnPeso.fija (by positivity : 0<3^(H+1))
    (((by decide : Nat.Coprime 2 3).pow_left L).pow_right _) 0 (3*y+2^j)
  rw [add_zero] at r
  have u : z%3≠0 := by
    have e := r.of_dvd (dvd_pow_self _ (by omega : H+1≠0))
    have v := CodexBPasoTernario.unidad 1 (by decide) j
    rw [mul_one] at v
    intro f
    rw [Nat.ModEq,Nat.mul_mod,f,mul_zero,Nat.zero_mod,Nat.mul_add_mod] at e
    exact v e.symm
  have c : z∈imagen a (B d h 1) (d+L) (d+1) := by rw [g];exact u
  obtain ⟨x,_,m,p,f⟩ := c
  let n := x/B d h 1
  have e : x=a+2^d*((3^h*1)*n) := by
    rw [←mul_assoc,←m];exact (Nat.mod_add_div x _).symm
  have p₁ : peso d x=d := by rw [e,(alzar _ _ _).2,k]
  rw [Cota.sumaPeso,p₁] at p
  rw [sumar] at f
  obtain ⟨i,l,v⟩ := CodexBTrazo.ecuacion
    (show CodexBTrazo.Trazo L 1 (iterar d x) z from ⟨f,by omega⟩)
  have q : iterar d x=y+3^H*n := by
    rw [e,(alzar _ _ _).1,k]
    unfold y H;rw [pow_add];ring
  rw [q,show 2^i+3*(y+3^H*n)=3*y+2^i+3^(H+1)*n by rw [pow_succ];ring] at v
  rw [v] at r
  have h₁ : 3*y+2^i ≡ 3*y+2^j [MOD 3^(H+1)] :=
    (show 3*y+2^i+3^(H+1)*n ≡ 3*y+2^i [MOD 3^(H+1)] from
      Nat.add_mul_mod_self_left _ _ _).symm.trans r
  have s := CodexBCicloTernario.distingue h₁.symm t
  have t₂ := Nat.mod_le i (largo H)
  change largo H≤L
  unfold j at *
  omega

theorem umbral (d h N : ℕ) :
    Pleno (2^d*3^h) (d+1) N ↔ d+largo (d+h)≤N := by
  rw [show 2^d*3^h=B d h 1 by unfold B;ring]
  constructor
  · intro p
    have b : 2^d-1<B d h 1 := by
      have e := Nat.le_mul_of_pos_right (2^d) (by positivity : 0<3^h*1)
      have : 0<2^d := by positivity
      unfold B;omega
    have u : 1∈imagen (2^d-1) (B d h 1) N (d+1) := by rw [p _ b];exact (by decide : 1%3≠0)
    obtain ⟨x,_,_,t,_⟩ := u
    have m := CodexBTrazo.cota N x
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d≤N)
    exact Nat.add_le_add_left (fuerza (CodexBRelojOptimo.unos d) (p _ b)) _
  intro t
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d≤N)
  exact suficiente (by omega)

theorem laboratorio (N : ℕ) : Pleno 589824 17 N ↔ 774840994≤N :=
  umbral 16 2 N

end CodexBFechaAlPesoMinimo
#print axioms CodexBFechaAlPesoMinimo.cabe
#print axioms CodexBFechaAlPesoMinimo.suficiente
#print axioms CodexBFechaAlPesoMinimo.fuerza
#print axioms CodexBFechaAlPesoMinimo.umbral
#print axioms CodexBFechaAlPesoMinimo.laboratorio
