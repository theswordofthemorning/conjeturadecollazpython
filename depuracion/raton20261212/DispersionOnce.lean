/- En cada bloque de la familia 4/11 difiere exactamente la mitad de las marcas. -/
import ParesOnce
namespace Camaleonas
open Salidas TresUnos

def distanciaLista : Nat → Nat → Palabra → Palabra → Nat
  | r,s,i::u,j::v =>
    (if (if i then r+1 else 0)=(if j then s+1 else 0) then 0 else 1) +
      distanciaLista (r+i.toNat) (s+j.toNat) u v
  | _,_,_,_ => 0

theorem distancia_unir {u v : Palabra} (hu : u.length=v.length) (r s : Nat) (w z : Palabra) :
    distanciaLista r s (u++w) (v++z) = distanciaLista r s u v +
      distanciaLista (r+u.count true) (s+v.count true) w z := by
  induction u generalizing v r s with
  | nil =>
    have : v=[] := List.eq_nil_of_length_eq_zero hu.symm
    subst v; simp [distanciaLista]
  | cons i u ih =>
    cases v with
    | nil => simp at hu
    | cons j v =>
      simp only [List.length_cons,Nat.succ.injEq] at hu
      rw [List.cons_append,List.cons_append,distanciaLista,distanciaLista,ih hu,←Nat.add_assoc]
      cases i <;> cases j <;> simp [Nat.add_comm,Nat.add_left_comm]

theorem distancia_bits (l x y : Nat) :
    distanciaLista 0 0 (bits l x) (bits l y)=diferencias l x y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [separar,separar,distancia_unir (by rw [bits_largo,bits_largo]),ih,
      (contar _ _).1,(contar _ _).1,diferencias]
    simp [bits,distanciaLista,bit,marca]

theorem distancia_pares (ds : Palabra) (r : Nat) :
    2*distanciaLista r r (lado true ds) (lado false ds)=(lado true ds).length := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    rw [lado,lado,distancia_unir (dos_pares d).1,←(dos_pares d).2.1,
      Nat.mul_add,ih,List.length_append]
    suffices 2*distanciaLista r r (parOnce d true) (parOnce d false)=(parOnce d true).length by omega
    cases d <;> simp [parOnce,distanciaLista]

theorem distancia_identica (w : Palabra) (r : Nat) : distanciaLista r r w w=0 := by
  induction w generalizing r with
  | nil => rfl
  | cons i w ih => simp [distanciaLista,ih]

theorem distancia_completa (ds : Palabra) (h p : Nat) :
    2*distanciaLista 0 0 (completarLado true h p ds) (completarLado false h p ds) =
      (lado true ds).length := by
  have ht := todos_los_ordenes ds
  unfold completarLado
  rw [List.append_assoc,List.append_assoc,distancia_unir ht.1,←ht.2.1,←ht.1,distancia_identica,
    Nat.add_zero,distancia_pares]

theorem dispersion {u q k x : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (hw : bits (u*k) x=dosMitades (u*k) (q*k) ds) :
    2*defectos (u*k) x=(lado true ds).length ∧ u*k/2≤2*defectos (u*k) x+9 := by
  have h₁ := datos_lado hf hk ha true
  have h₂ := datos_lado hf hk ha false
  unfold dosMitades at hw
  obtain ⟨he,hu⟩ := inicio_palabra (inicio_palabra hw).1
  rw [h₁.1] at he
  rw [h₁.1,h₂.1] at hu
  rw [defectos,←distancia_bits,he,hu,distancia_completa]
  exact ⟨rfl,h₁.2.2.2⟩

theorem fuera_de_intervalos {u q k x : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (hw : bits (u*k) x=dosMitades (u*k) (q*k) ds)
    (D : Nat) : ¬Cerca D (u*k) x := by
  rintro ⟨m,L,_,hl,hc⟩
  have hh := (dispersion hf hk ha hw).2
  have hd : defectos (u*k) x ≤ L := numero_errores hc
  rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

theorem d_maximo (t l x y : Nat) : diferencias (t+l) x y≤diferencias t x y+l := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ l ih => rw [←Nat.add_assoc,diferencias]; split <;> omega

theorem sin_diferencias {t l x y : Nat} (hc : Comun t l x y) :
    diferencias (t+l) x y=diferencias t x y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [←Nat.add_assoc,diferencias,if_pos (hc l (by omega)),Nat.add_zero]
    exact ih (fun i h => hc i (by omega))

theorem fuera_de_centro {u q k x : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (hw : bits (u*k) x=dosMitades (u*k) (q*k) ds) :
    ¬Centro (u*k) x := by
  rintro ⟨t,l,ht,hl,hc⟩
  have hh := (dispersion hf hk ha hw).2
  unfold defectos at hh
  have hu := d_maximo (t+l) (u*k/2-(t+l)) x (iterar (u*k/2) x)
  rw [Nat.add_sub_of_le ht,sin_diferencias hc] at hu
  have hv := d_maximo 0 t x (iterar (u*k/2) x)
  rw [Nat.zero_add,diferencias] at hv
  rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

#print axioms distancia_bits
#print axioms dispersion
#print axioms fuera_de_intervalos
#print axioms fuera_de_centro
end Camaleonas
