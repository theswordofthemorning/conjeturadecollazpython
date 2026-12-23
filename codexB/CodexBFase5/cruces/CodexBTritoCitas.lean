import CodexBBitCitas
import CodexBMaximo

/- Codex B · La casilla (0,D) detecta el módulo ternario.
   El único peso que puede romper la periodicidad de nivel D−1
   es D y se realiza exactamente en x ≡ −1 mod 3^D. -/
namespace CodexBTritoCitas
open Salidas Reinicios Finset CodexBCuentaCitas CodexBBiyectaCita CodexBBitCitas
attribute [local irreducible] T iterar peso
variable {D d u M x y z k : ℕ}

def primera (D x : ℕ) := #(antes x 0 D)
def sube (d k u y : ℕ) := y+2^d*(3^(k-peso d y)*u)

theorem entrada (a : 0<x) :
    y∈antes x 0 (D+1) ↔ iterar (D+1) y=x ∧ 2^(D+1)<3^peso (D+1) y := by
  have e := (impar D (peso (D+1) y)).symm
  rw [mem_antes,Gana,CodexBPrecioTecho.Mejora,iterar,peso,pow_zero,pow_zero,mul_one,one_mul]
  have b : iterar (D+1) y=x → 0<y := by
    intro g
    exact CodexBSeisElevado.positiva (d:=D+1) (i:=0) a (by rw [show iterar 0 x=x by rw [iterar]];exact g)
  omega

theorem llena (h : peso d y=d) : 2^d*(iterar d y+1)=3^d*(y+1) := by
  induction d generalizing y with
  | zero => rw [iterar,pow_zero,pow_zero]
  | succ d ih =>
    rw [peso] at h
    have b := CodexBTrazo.cota d (T y)
    have e : 2*(T y+1)=3*(y+1) := by rw [T,ite_eq_right (by omega)];omega
    rw [iterar,pow_succ',mul_assoc,ih (by omega),pow_succ,mul_assoc (3^d),←e,mul_left_comm]

theorem no_llena (h : iterar (D+1) y=x) (r : ¬3^(D+1)∣x+1) : peso (D+1) y≤D := by
  have v := CodexBTrazo.cota (D+1) y
  by_contra! t
  have e := llena (show peso (D+1) y=D+1 by omega)
  rw [h] at e
  exact r ((Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left ⟨_,e⟩)

theorem peso_sube (d k u y : ℕ) : peso d (sube d k u y)=peso d y := (alzar _ _ _).2

theorem imagen (a : 0<x) (h : ∀ y∈antes x 0 (D+1), peso (D+1) y≤k) (u : ℕ) :
    (antes x 0 (D+1)).image (sube (D+1) k u) ⊆ antes (x+3^k*u) 0 (D+1) ∧
    #((antes x 0 (D+1)).image (sube (D+1) k u))=primera (D+1) x := by
  constructor
  · intro v t
    obtain ⟨y,b,rfl⟩ := mem_image.mp t
    have g := (entrada a).mp b
    rw [entrada (by omega),peso_sube,sube,(alzar _ _ _).1,g.1,
      ←mul_assoc (3^_),←pow_add,Nat.add_sub_of_le (h _ b)]
    exact ⟨rfl,g.2⟩
  apply card_image_of_injOn
  intro y _ z _ b
  have r : peso (D+1) y=peso (D+1) z := by rw [←peso_sube _ k u y,b,peso_sube]
  rw [sube,sube,r] at b
  exact Nat.add_right_cancel b

theorem crece (a : 0<x) (u D : ℕ) :
    primera (D+1) x≤primera (D+1) (x+3^(D+1)*u) := by
  obtain ⟨h,r⟩ := imagen (D:=D) (k:=D+1) a (fun _ _=>CodexBTrazo.cota _ _) u
  rw [←r]
  exact card_le_card h

theorem separa (D : ℕ) (p : 0<u) (b : ¬3∣u) :
    ∃ x, 0<x ∧ primera (D+1) x<primera (D+1) (x+3^D*u) := by
  let x := 2*(3^D*u)-1
  have q : 0<3^D*u := by positivity
  have a : 0<x := by unfold x;omega
  have r : ¬3^(D+1)∣x+1 := by
    rw [show x+1=3^D*(2*u) by unfold x;rw [mul_left_comm (3^D)];omega,pow_succ]
    intro t
    exact b ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by positivity) t))
  have h : ∀ y∈antes x 0 (D+1), peso (D+1) y≤D := fun _ g=>no_llena ((entrada a).mp g).1 r
  obtain ⟨j,v⟩ := imagen a h u
  refine ⟨x,a,?_⟩
  rw [←v]
  apply card_lt_card
  apply (ssubset_iff_of_subset j).mpr
  obtain ⟨t,l⟩ := CodexBMaximo.todos_impares (D+1) u p
  refine ⟨2^(D+1)*u-1,?_,?_⟩
  · rw [entrada (by omega),t,l,pow_succ 3 D,mul_assoc]
    constructor
    · unfold x;rw [mul_left_comm (3^D)];omega
    rw [←pow_succ]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  intro w
  obtain ⟨y,m,e⟩ := mem_image.mp w
  rw [←e,peso_sube] at l
  exact (h _ m).not_gt (by omega)

theorem minimo (D M : ℕ) : Repite (primera D) M ↔ 3^D∣M := by
  cases D with
  | zero =>
    have h := (CodexBBitCitas.minimo 0 M).mpr (by simp)
    exact iff_of_true h (by simp)
  | succ D =>
    constructor
    · intro g
      by_contra h
      obtain ⟨u,a,b,t⟩ := quita (by decide : 1<3)
        (Nat.pos_of_ne_zero (fun v=>h (by rw [v];exact dvd_zero _))) g h
      obtain ⟨x,c,l⟩ := separa D a b
      exact l.ne (t x c)
    rintro ⟨u,rfl⟩ x a
    apply Nat.le_antisymm (crece a u D)
    have g := crece (x:=x+3^(D+1)*u) (by omega) ((2^(D+1)-1)*u) D
    have e : x+3^(D+1)*u+3^(D+1)*((2^(D+1)-1)*u)=x+6^(D+1)*u := by
      have f : 0<2^(D+1) := by positivity
      rw [add_assoc,←mul_add,←one_add_mul,show 1+(2^(D+1)-1)=2^(D+1) by omega,
        ←mul_assoc,←mul_pow,show (3:ℕ)*2=6 by rfl]
    rw [e] at g
    exact g.trans_eq (seis (D+1) u x a 0 (Nat.zero_le _) _ le_rfl).symm

end CodexBTritoCitas
#print axioms CodexBTritoCitas.entrada
#print axioms CodexBTritoCitas.llena
#print axioms CodexBTritoCitas.no_llena
#print axioms CodexBTritoCitas.imagen
#print axioms CodexBTritoCitas.separa
#print axioms CodexBTritoCitas.minimo

