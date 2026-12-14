/- El recuento exacto de un bloque depende sólo de la paridad de la semilla. -/
import PermutarRama

namespace PlazoRama
open Salidas SieteRelojes TresUnos Segunda

def prueba (m d x : Nat) : Bool :=
  iterar (m+1) x == iterar (m+1) (destino x d) &&
    peso (m+1) x == 2*d+peso (m+1) (destino x d)

def todas (m : Nat) (ds : List Nat) (x : Nat) : Bool :=
  ds.all (fun d => prueba m d x)

def cuenta (m : Nat) (ds : List Nat) (s : Nat) :=
  (List.range (2^m)).countP (fun j => todas m ds (2*j+s))

theorem comprobacion (m d x : Nat) : prueba m d x=true ↔ Exito m d x := by
  simp only [prueba,Bool.and_eq_true,beq_iff_eq,Exito,PodaM.Apto,Nat.zero_add]

theorem caracterizar (m : Nat) (ds : List Nat) (x : Nat) :
    todas m ds x=true ↔ ∀ d ∈ ds, Exito m d x := by
  simp only [todas,List.all_eq_true,comprobacion]

theorem por_modulo {m x y : Nat} (ds : List Nat) (he : x%2^(m+1)=y%2^(m+1)) :
    todas m ds x=todas m ds y := by
  apply Bool.eq_iff_iff.mpr
  rw [caracterizar,caracterizar]
  exact ⟨fun h d hd => (exito_resto d he).mp (h d hd),
    fun h d hd => (exito_resto d he).mpr (h d hd)⟩

theorem bloque (w n m : Nat) (ds : List Nat) :
    (List.range (2^m)).countP (fun i => todas m ds (destino w (n+i))) =
      cuenta m ds (w%2) := by
  unfold cuenta
  conv => rhs; rw [← (permutacion w n m).countP_eq, List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply,caracterizar]
  exact ⟨fun h d hd => (indice w n m i d).mp (h d hd),
    fun h d hd => (indice w n m i d).mpr (h d hd)⟩

theorem grande {w n m : Nat} (hn : m+3≤2*n) :
    5*3^(m+1)≤4*destino w n+1 := by
  rw [escala,show 9^n=3^(2*n) by rw [Nat.pow_mul]]
  have hu : 3^(m+1+2)≤3^(2*n) := Nat.pow_le_pow_right (by decide) hn
  rw [Nat.pow_add 3 (m+1) 2] at hu
  exact Nat.le_trans (by omega : 5*3^(m+1)≤3^(2*n)) (Nat.le_mul_of_pos_right _ (by omega))

theorem real {w n m : Nat} (ds : List Nat) (hn : m+3≤2*n) :
    todas m ds (destino w n)=true ↔ ∀ d ∈ ds, Cita (m+1) (destino w n) (destino w (n+d)) := by
  rw [caracterizar]
  constructor
  · intro h d hd
    rw [← CotaRama.concatenar]
    exact (fisica (grande hn)).mpr (h d hd)
  intro h d hd
  apply (fisica (grande hn)).mp
  rw [CotaRama.concatenar]
  exact h d hd

theorem inyecta {r a b u : Nat} (ho : u%2=1) (_ha : a<2^r) (hb : b<2^r)
    (hl : a≤b) (he : u*a%2^r=u*b%2^r) : a=b := by
  have hd : 2^r ∣ u*(b-a) := by
    rw [Nat.mul_sub]
    have h1 := Nat.mod_add_div (u*a) (2^r)
    have h2 := Nat.mod_add_div (u*b) (2^r)
    rw [he] at h1
    rw [←h2,←h1]
    rw [Nat.add_sub_add_left]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have hh := Transporte.cancelar_impar _ _ _ ho hd
  by_cases hs : a=b
  · exact hs
  exact False.elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hh)

theorem afin_impar (n r u : Nat) (ho : u%2=1) :
    ((List.range (2^r)).map (fun i => (n+u*i)%2^r)).Perm (List.range (2^r)) := by
  apply permutar_rango
  · exact fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  intro i j hi hj he
  have hh : u*i%2^r=u*j%2^r := by
    obtain ⟨a,b,hb⟩ := Nat.mod_eq_mod_iff.mp he
    exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
  rcases Nat.le_total i j with hg|hg
  · exact inyecta ho hi hj hg hh
  exact (inyecta ho hj hi hg hh.symm).symm

theorem horizontal (k m : Nat) (ds : List Nat) :
    (List.range (2^(m+1))).countP (fun i => todas m ds (Q (k+i))) =
      (List.range (2^(m+1))).countP (todas m ds) := by
  conv => rhs; rw [← (afin_impar (Q k) (m+1) 81 (by decide)).countP_eq,List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply]
  rw [por_modulo (m:=m) (x:=Q (k+i)) (y:=(Q k+81*i)%2^(m+1)) ds
    (by rw [Nat.mod_mod,show Q (k+i)=Q k+81*i by unfold Q; omega])]

#print axioms bloque
#print axioms real
#print axioms horizontal
end PlazoRama
