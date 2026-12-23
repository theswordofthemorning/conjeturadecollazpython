import CodexBAjusteEnlace

/- Codex B · Se eligen los bits de la entrada para insertar una
   racha impar y luego divisiones. Se obtiene una casilla ternaria
   completa a la salida. Ambos restos quedan normalizados. -/
namespace CodexBAjusteDeSalida
open CodexBAjusteEnlace CodexBArranque CodexBResiduoTrazo Salidas Reinicios
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s k a l e g p f : ℕ}

def Ajusta (g f p a l e : ℕ) :=
  ∃ u<2^(16+a+l), ∃ v<3^(a-e+p), ∀ n,
    3^a*(g+3^p*(u+2^(16+a+l)*n)+1)=
    2^a*(2^l*(f+2^16*3^e*(v+3^(a-e+p)*n))+1)

theorem prepara (q : e≤a) (h : g<3^p) (t : f<2^16*3^e)
    (d : 3^e∣2^l*f+1) : Ajusta g f p a l e := by
  obtain ⟨y,b⟩ := d
  have py : 0<y := by
    by_contra! c
    rw [show y=0 by omega,mul_zero] at b;omega
  have cy : y≤2^(16+l) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^e)
    rw [←b,pow_add]
    have m := Nat.mul_lt_mul_of_pos_left t (by positivity : 0<2^l)
    rw [show 2^l*(2^16*3^e)=3^e*(2^16*2^l) by ring] at m
    exact m
  have s : 3^(a-e)*(g+1)≤3^(a-e+p) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ h
  have r : 2^a*y≤2^(16+a+l) := by
    rw [show 16+a+l=a+(16+l) by omega,pow_add]
    exact Nat.mul_le_mul_left _ cy
  obtain ⟨u,hu,v,hv,z⟩ := rectangulo_pos (Nat.Coprime.pow _ _ (by decide))
    (by positivity) (by positivity) s r
  refine ⟨u,hu,v,hv,?_⟩
  intro n
  have c := congrArg (fun i=>3^e*i) z
  have hp : 3^(a-e)*3^e=3^a := by rw [←pow_add,Nat.sub_add_cancel q]
  rw [pow_add 3 (a-e) p,pow_add 2 (16+a) l,pow_add 2 16 a] at c ⊢
  calc
    _ = 3^e*(3^(a-e)*(g+1)+3^(a-e)*3^p*u)+
          3^a*3^p*(2^16*2^a*2^l)*n := by rw [←hp];ring
    _ = 2^a*((2^l*f+1)+2^l*(2^16*3^e*(v+3^(a-e)*3^p*n))) := by
      rw [c,b,←hp];ring
    _ = _ := by ring

theorem fija (t : Padre r) (q : e≤a) (h : f<2^16*3^e) (d : 3^e∣2^l*f+1) :
    ∃ u<2^(16+a+l), ∃ v<3^(a-e+(2+peso 16 r)), ∀ n,
      3^a*(iterar 16 (P r (u+2^(16+a+l)*n))+1)=
      2^a*(2^l*(f+2^16*3^e*(v+3^(a-e+(2+peso 16 r))*n))+1) := by
  have z : iterar 16 r<3^(2+peso 16 r) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 r t).2
  obtain ⟨u,hu,v,hv,m⟩ := prepara q z h d
  refine ⟨u,hu,v,hv,fun n=>?_⟩
  have tr (j : ℕ) : iterar 16 (P r j)=iterar 16 r+3^(2+peso 16 r)*j :=
    (avanza r 16 2 j).1
  rw [tr,m]

end CodexBAjusteDeSalida
#print axioms CodexBAjusteDeSalida.prepara
#print axioms CodexBAjusteDeSalida.fija
