import CodexBParejasOnce

/- Codex B · Tres listas disjuntas de pares para las clases uno y seis.
   Las cuentas provienen de QuinceMenos, incluida la no repetición. -/
namespace CodexBCuentaParejasOnce
open CodexBParejasOnce CodexBArranque Salidas Reinicios QuinceMenos
open CodexBOncePrefijo
variable {r s : ℕ}

def salida := pendientes.filter (fun r=>decide (peso 16 r=11))
def destino (a : ℕ) := pendientes.filter (fun s=>decide (s%9=a))
def grupo (a : ℕ) := salida.filter (fun r=>decide (r%65536=a))

set_option maxRecDepth 45000
set_option maxHeartbeats 150000000
set_option Elab.async false

theorem once : salida.length=2625 := by decide +kernel
theorem uno : (destino 1).length=1360 := by decide +kernel
theorem seis : (destino 6).length=1360 := by decide +kernel
theorem catorce : (grupo 47871).length=5 := by decide +kernel
theorem quince : (grupo 53759).length=5 := by decide +kernel

def normales := salida.filter (fun r=>decide (r%65536≠47871 ∧ r%65536≠53759))

theorem resta : normales.length=2615 := by decide +kernel

attribute [local irreducible] salida destino grupo normales pendientes
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

def duros := (salida ×ˢ destino 6) ++ (normales ×ˢ destino 1)
def raros := (grupo 47871 ×ˢ destino 1) ++ (grupo 53759 ×ˢ destino 1)
attribute [local irreducible] duros raros

theorem pleno : (r,s)∈duros ↔ Padre r ∧ Padre s ∧ Plena r s := by
  rw [duros,List.mem_append,List.mem_product,List.mem_product]
  simp only [normales,salida,destino,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨⟨p,h⟩,q,m⟩|⟨⟨⟨p,h⟩,b,c⟩,q,m⟩)
    · exact ⟨p,q,⟨h,.inl m⟩,fun e=>by have := e.1;omega⟩
    exact ⟨p,q,⟨h,.inr m⟩,fun e=>by have := e.2;omega⟩
  rintro ⟨p,q,⟨h,m|m⟩,e⟩
  · exact .inl ⟨⟨p,h⟩,q,m⟩
  exact .inr ⟨⟨⟨p,h⟩,fun b=>e ⟨m,.inl b⟩,fun c=>e ⟨m,.inr c⟩⟩,q,m⟩

theorem excepcion : (r,s)∈raros ↔ Padre r ∧ Padre s ∧ Dificil r s ∧ Excepcion r s := by
  rw [raros,List.mem_append,List.mem_product,List.mem_product]
  simp only [salida,destino,grupo,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨⟨⟨p,h⟩,a⟩,q,m⟩|⟨⟨⟨p,h⟩,a⟩,q,m⟩)
    · exact ⟨p,q,⟨h,.inr m⟩,m,.inl a⟩
    exact ⟨p,q,⟨h,.inr m⟩,m,.inr a⟩
  rintro ⟨p,q,h,m,a|a⟩
  · exact .inl ⟨⟨⟨p,h.1⟩,a⟩,q,m⟩
  exact .inr ⟨⟨⟨p,h.1⟩,a⟩,q,m⟩

theorem distintos : duros.Nodup ∧ raros.Nodup := by
  have e := CodexBPadresAltos.sin_repeticiones
  have a : salida.Nodup := by rw [salida];exact e.filter _
  have b (i : ℕ) : (destino i).Nodup := by rw [destino];exact e.filter _
  have c : normales.Nodup := by rw [normales];exact a.filter _
  have d (i : ℕ) : (grupo i).Nodup := by rw [grupo];exact a.filter _
  rw [duros,raros,List.nodup_append,List.nodup_append]
  refine ⟨⟨a.product (b _),c.product (b _),?_⟩,⟨(d _).product (b _),(d _).product (b _),?_⟩⟩
  · rintro ⟨r,s⟩ h _ j rfl
    have l := (List.mem_product.mp h).2
    have k := (List.mem_product.mp j).2
    simp only [destino,List.mem_filter,decide_eq_true_eq] at l k
    omega
  rintro ⟨r,s⟩ h _ j rfl
  have l := (List.mem_product.mp h).1
  have k := (List.mem_product.mp j).1
  simp only [grupo,List.mem_filter,decide_eq_true_eq] at l k
  omega

theorem cantidad : duros.length=7126400 ∧ raros.length=13600 := by
  constructor
  · rw [duros,List.length_append,List.length_product,List.length_product,once,seis,resta,uno]
  rw [raros,List.length_append,List.length_product,List.length_product,catorce,quince,uno]

end CodexBCuentaParejasOnce
#print axioms CodexBCuentaParejasOnce.pleno
#print axioms CodexBCuentaParejasOnce.excepcion
#print axioms CodexBCuentaParejasOnce.distintos
#print axioms CodexBCuentaParejasOnce.cantidad
